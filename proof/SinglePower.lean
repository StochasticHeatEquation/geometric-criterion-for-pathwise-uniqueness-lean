import FirstInputs

/- Uniform deterministic-start moments at every pole strictly past the
observation time. Constants do not depend on the mass or a density of
the starting measure. -/
open MeasureTheory Set Filter Unified SheTheorem SHEClosed.Joint SHEClosed.Actual
  SHEClosed.Conditional Unified.Mild
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {q k γ α C : ℝ}

theorem positiveMoment {f : Ω → ℝ} (mf : Measurable f) (pf : ∀ w, 0 ≤ f w)
    (hq : 0 < q) (hc : 0 ≤ C) (h : eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal C) :
    Integrable (fun w => f w ^ q) P ∧ (∫ w, f w ^ q ∂P) ≤ C^q := by
  have n : (fun w => ‖f w‖ ^ q) = (fun w => f w ^ q) := by
    ext w
    rw [Real.norm_of_nonneg (pf w)]
  have b : eLpNorm (fun w => f w ^ q) 1 P ≤ ENNReal.ofReal (C^q) := by
    rw [← n,eLpNorm_norm_rpow f mf.aestronglyMeasurable hq,one_mul,
      ← ENNReal.ofReal_rpow_of_nonneg hc hq.le]
    exact ENNReal.rpow_le_rpow h hq.le
  have i : Integrable (fun w => f w ^ q) P :=
    memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_pos zero_lt_one).mpr (b.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨i,?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm i.aestronglyMeasurable] at b
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rw [← integral_norm_eq_lintegral_eNorm i.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity)] at e
  exact (integral_mono i i.norm (fun _ => le_abs_self _)).trans e

theorem positiveGrowth {z : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ C) (hq : 0 ≤ q)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (z + C*(1+z^γ))^q ≤ (1+2*C)^q * (1+z^q) := by
  rcases le_total z 1 with h|h
  · have g := Real.rpow_le_one hz h hg
    exact (Real.rpow_le_rpow (by positivity) (show z+C*(1+z^γ) ≤ 1+2*C by nlinarith) hq).trans
      (le_mul_of_one_le_right (by positivity) (by simp [Real.rpow_nonneg hz]))
  · have g := (Real.rpow_le_rpow_of_exponent_le h hg').trans_eq (Real.rpow_one _)
    refine (Real.rpow_le_rpow (by positivity)
      (show z+C*(1+z^γ) ≤ (1+2*C)*z by nlinarith) hq).trans ?_
    rw [Real.mul_rpow (by positivity) hz]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

noncomputable def probePower (r k d x q : ℝ) (ν : FiniteMeasure ℝ) :=
  (r^(-k)*HeatStart.evolve ν d x)^q

theorem probeMeas {d : ℝ} (hd : 0 < d) (r k x q : ℝ) :
    Measurable (probePower r k d x q) :=
  ((atRight (g:=fun ν => HeatStart.evolve ν d) (shiftedMeas hd) x).const_mul _).pow_const _

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {J : Test → Ω → ℝ} {T : ℝ≥0} {r h : ℝ}

theorem probeBound (path : Paths.WeakData P F α μ X u)
    (op : Operator P X T J) (bound : SmoothedBound P μ J T k γ q C)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hq : 1 ≤ q) (hc : 0 ≤ C) (hr : (T:ℝ) < r) (x : ℝ) :
    Integrable (fun w => probePower r k (r-T) x q (X T w)) P ∧
      (∫ w, probePower r k (r-T) x q (X T w) ∂P) ≤ (1+2*C)^q * (1+probePower r k r x q μ) := by
  let z := HeatStart.evolve μ r x / r^k
  let f (w : Ω) := r^(-k)*HeatStart.evolve (X T w) (r-T) x
  have hr0 := (NNReal.coe_nonneg T).trans_lt hr
  have hz : 0 ≤ z := div_nonneg (HeatStart.nonneg _ _ _) (by positivity)
  have hp := zero_lt_one.trans_le hq
  have mf : Measurable f := ((atRight (g:=fun ν => HeatStart.evolve ν (r-T))
    (shiftedMeas (sub_pos.mpr hr)) x).comp (path.adapted.measurable (i:=T))).const_mul _
  have pf (w) : 0 ≤ f w := mul_nonneg (by positivity) (HeatStart.nonneg _ _ _)
  have b : eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal (z+C*(1+z^γ)) := by
    have e : f =ᵐ[P] (fun _ => z) + (fun w => J (onTime T (MildKernel.φ r x)) w / r^k) := by
      filter_upwards [op.smoothed path.cadlag path.initial hr x] with w hw
      unfold f z
      rw [hw,Pi.add_apply,Real.rpow_neg hr0.le]
      ring
    rw [eLpNorm_congr_ae e,ENNReal.ofReal_add hz (by positivity)]
    apply (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)).trans
    rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      measure_univ,ENNReal.one_rpow,mul_one,Real.eNorm_of_nonneg hz]
    exact add_le_add le_rfl (bound r hr x)
  obtain ⟨i,d⟩ := positiveMoment mf pf hp (by positivity) b
  refine ⟨i,d.trans ((positiveGrowth hz hc hp.le hg hg').trans_eq ?_)⟩
  unfold probePower z
  rw [Real.rpow_neg hr0.le,div_eq_inv_mul]


noncomputable def smoothedPowers (P : Measure Ω) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (k q C : ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ r : ℝ, (T:ℝ) < r → ∀ x : ℝ,
    Integrable (fun w => probePower r k (r-T) x q (X T w)) P ∧
    (∫ w, probePower r k (r-T) x q (X T w) ∂P) ≤ (1+2*C)^q * (1+probePower r k r x q μ)

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem gaussianPowers (sol : Gaussian.WeakSolution W γ μ X u) (hq : 1 ≤ q) :
    smoothedPowers P μ X (scaling 2 γ) q (whiteBound γ q) := by
  intro T r hr x
  obtain ⟨J,op,b⟩ := gaussian_smoothed sol hq T
  exact probeBound sol.paths op b ((by norm_num : (0:ℝ) ≤ 1/2).trans sol.admissible.1)
    sol.admissible.2.le hq ENNReal.toReal_nonneg hr x

theorem stablePowers (sol : Stable.LocalWeakSolution D γ μ X u) (hq : 1 ≤ q) (hα : q < a.val) :
    smoothedPowers P μ X (scaling a.val γ) q (jumpBound a γ q) := by
  intro T r hr x
  obtain ⟨J,op,b⟩ := stable_smoothed sol hq hα T
  exact probeBound sol.paths op b
    ((div_nonneg zero_le_one (zero_lt_one.trans a.property.1).le).trans sol.admissible.1)
    sol.admissible.2.le hq ENNReal.toReal_nonneg hr x

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] m in
theorem probeRescale (ν : FiniteMeasure ℝ) (hh : 0 < h) (k x q : ℝ) :
    probePower h k h x q ν = ((4:ℝ)^k)^q * probePower (4*h) k h x q ν := by
  unfold probePower
  rw [← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (HeatStart.nonneg _ _ _)),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hh.le,← mul_assoc,← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 4),add_neg_cancel,Real.rpow_zero,one_mul]

noncomputable def powerFactor (k q C : ℝ) := ((4:ℝ)^k)^q * (1+2*C)^q

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem probeAtQuarter (mom : smoothedPowers P μ X k q C) (hh : 0 < h) (x : ℝ) :
    let f := fun w => probePower h k h x q (X (3*h).toNNReal w)
    Integrable f P ∧ (∫ w, f w ∂P) ≤ powerFactor k q C * (1+probePower (4*h) k (4*h) x q μ) := by
  have he : ((3*h).toNNReal : ℝ) = 3*h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨i,b⟩ := mom (3*h).toNNReal (4*h) (by rw [he]; linarith) x
  rw [he,show 4*h-3*h=h by ring] at i b
  dsimp only
  simp_rw [probeRescale _ hh]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,powerFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end CriticalGeometry

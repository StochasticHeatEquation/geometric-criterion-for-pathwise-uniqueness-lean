import StageKernel

/- The physical Y₁₂₈ estimate at every scale ratio in [1/2,1].
It uses only the original weak solution, including the stable local
form. No restart, spectral or weak convergence hypothesis is used. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {s r t k q C γ : ℝ} {T : ℝ≥0} {μ : FiniteMeasure ℝ}

theorem poleWide (μ : FiniteMeasure ℝ) (hs : 0 < s) (ht : t ∈ Icc (64*s) (128*s))
    (hk : 0 ≤ k) (x : ℝ) :
    t^(-k)*HeatStart.evolve μ t x ≤ 4 * heatMoment (focus s k x μ) 256 := by
  have b : t/s ∈ Icc (64:ℝ) 256 :=
    ⟨(le_div_iff₀ hs).mpr ht.1,(div_le_iff₀ hs).mpr (by linarith [ht.2])⟩
  have h : 0 < t/s := by linarith [b.1]
  have u := scaleWide (focus s k x μ) b
  have eq : heatMoment (focus s k x μ) (t/s) = s^(-k) * HeatStart.evolve μ t x := by
    rw [focus,rawZoomMean μ k x hs h,mul_div_cancel₀ _ hs.ne']
  rw [eq] at u
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs
    (show s ≤ t by linarith [ht.1]) (neg_nonpos.mpr hk)) (HeatStart.nonneg _ _ _)).trans u

theorem probeWide (μ : FiniteMeasure ℝ) (hr : 0 < r) (ht : 0 < t) (k x q : ℝ) :
    wideAt r k x μ ^ q = ((t/r)^k)^q * probePower t k (r*128) x q μ := by
  rw [wideAt,focus,rawZoomMean μ k x hr (by norm_num),probePower,
    ← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (HeatStart.nonneg _ _ _)),
    ← mul_assoc,Real.div_rpow ht.le hr.le,div_mul_eq_mul_div,← Real.rpow_add ht,add_neg_cancel,
    Real.rpow_zero,Real.rpow_neg hr.le,one_div]

theorem growWide {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (h : z ≤ 4*w) (hq : 0 ≤ q) :
    1 + z^q ≤ (1+4^q)*(1+w)^q := by
  rw [add_mul,one_mul]
  apply add_le_add (Real.one_le_rpow (le_add_of_nonneg_right hw) hq)
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  exact Real.rpow_le_rpow hz (by linarith) hq

noncomputable def adjacentFactor (k q C : ℝ) := ((129:ℝ)^k)^q * (1+2*C)^q * (1+4^q)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem adjacentMoment (mom : smoothedPowers P μ X k q C) (hc : 0 ≤ C)
    (hk : 0 ≤ k) (hq : 0 ≤ q) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (he : r + (T:ℝ) = s) (x : ℝ) :
    Integrable (fun w => wideAt r k x (X T w)^q) P ∧
    (∫ w, wideAt r k x (X T w)^q ∂P) ≤
      adjacentFactor k q C * (1 + heatMoment (focus s k x μ) 256)^q := by
  let t := (T:ℝ) + r*128
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have b : t ∈ Icc (64*s) (128*s) := by
    unfold t
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨i,a⟩ := mom T t (by unfold t; linarith) x
  rw [show t-T = r*128 by unfold t; ring] at i a
  have p := growWide (mul_nonneg (Real.rpow_nonneg ht.le _) (HeatStart.nonneg _ _ _))
    (heatMomentNonneg _ _) (poleWide μ hs b hk x) hq
  have m : ((t/r)^k)^q ≤ ((129:ℝ)^k)^q := by
    apply Real.rpow_le_rpow (by positivity) _ hq
    apply Real.rpow_le_rpow (by positivity) _ hk
    rw [div_le_iff₀ hp]
    unfold t
    linarith [hr.1]
  simp_rw [fun ν => probeWide ν hp ht k x q]
  refine ⟨i.const_mul _,?_⟩
  rw [integral_const_mul,adjacentFactor]
  have h := a.trans (mul_le_mul_of_nonneg_left p (by positivity))
  refine (mul_le_mul m h ?_ (by positivity)).trans_eq (by ring)
  exact integral_nonneg fun w => Real.rpow_nonneg (mul_nonneg (by positivity)
    (HeatStart.nonneg _ _ _)) _

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Index} {D : MarkedPRM a P F}

theorem gaussianWide (sol : Gaussian.WeakSolution W γ μ X u)
    (hq : 1 ≤ q) (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (he : r + (T:ℝ) = s) (x : ℝ) :
    let k := scaling 2 γ
    Integrable (fun w => wideAt r k x (X T w)^q) P ∧
    (∫ w, wideAt r k x (X T w)^q ∂P) ≤
      adjacentFactor k q (whiteBound γ q) * (1 + heatMoment (focus s k x μ) 256)^q :=
  adjacentMoment (gaussianPowers sol hq) ENNReal.toReal_nonneg
    (scalingPositive (by norm_num) le_rfl sol.admissible.2) (zero_le_one.trans hq) hs hr he x

theorem stableWide (sol : LocalWeakSolution D γ μ X u)
    (hq : 1 ≤ q) (ha : q < a.val) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (he : r + (T:ℝ) = s) (x : ℝ) :
    let k := scaling a.val γ
    Integrable (fun w => wideAt r k x (X T w)^q) P ∧
    (∫ w, wideAt r k x (X T w)^q ∂P) ≤
      adjacentFactor k q (jumpBound a γ q) * (1 + heatMoment (focus s k x μ) 256)^q :=
  adjacentMoment (stablePowers sol hq ha) ENNReal.toReal_nonneg
    (scalingPositive a.property.1 a.property.2.le sol.admissible.2)
    (zero_le_one.trans hq) hs hr he x

end CriticalGeometry

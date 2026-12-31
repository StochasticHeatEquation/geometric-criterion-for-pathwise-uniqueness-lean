import Unified.DotTakeover.G04Laplace.G04MassMomentR2
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual

/-- The small-time loss multiplies the initial mass, not the mass-independent
constant. No hypothesis of a nonzero initial measure is used. -/
theorem power_mass_window {s a q K m c : ℝ} {A : ℝ≥0∞}
    (ha : 0 < a) (has : a ≤ s) (hq : 0 < q) (hK : 0 ≤ K)
    (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hA : A ^ (1/q:ℝ) ≤ ENNReal.ofReal (K * (1 + (m*c)*s^(-(1/2:ℝ))))) :
    A ≤ ENNReal.ofReal (((2*K)^q * (1+c^q)) * (1 + a^(-q/2)*m^q)) := by
  let x := (m*c)*a^(-(1/2:ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hA' : A ^ (1/q:ℝ) ≤ ENNReal.ofReal (K*(1+x)) := by
    apply hA.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hK
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha has (by norm_num)) (by positivity)
  have h := ENNReal.rpow_le_rpow hA' hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hh : (K*(1+x))^q ≤ (2*K)^q*(1+x^q) := by
    rcases le_total x 1 with h1 | h1
    · exact (Real.rpow_le_rpow (by positivity)
        (show K*(1+x) ≤ 2*K by nlinarith) hq.le).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hx q)))
    · have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ K*(1+x))
        (show K*(1+x) ≤ 2*K*x by nlinarith) hq.le
      rw [Real.mul_rpow (by positivity) hx] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  apply hh.trans
  rw [mul_assoc]
  have hxq : x^q = m^q * c^q * a^(-q/2) := by
    dsimp [x]
    rw [Real.mul_rpow (mul_nonneg hm hc) (Real.rpow_nonneg ha.le _),
      Real.mul_rpow hm hc, ← Real.rpow_mul ha.le]
    congr 1
    congr 1
    ring
  rw [hxq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [Real.rpow_nonneg hm q,Real.rpow_nonneg hc q,Real.rpow_nonneg ha.le (-q/2)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ q k C t : ℝ}

theorem predictable_window_mass (path : Paths.WeakData P F a μ X u)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  let H := predictCMass μ t k γ C
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hH : 0 ≤ H := predictCMass_nonneg μ ht k γ hc
  refine ⟨(2*H)^q*(1+c^q),by positivity,?_⟩
  intro a₀ ha
  have hm := predictable_norm_mass path smoothing hk hg hg' hc hq t
  have hle : (volume.restrict (Icc a₀ t)).prod (volume : Measure ℝ) ≤
      (volume.restrict (Ioc 0 t)).prod volume := by
    apply Measure.prod_mono _ le_rfl
    have hsubset : Icc a₀ t ⊆ Ioc (0:ℝ) t := fun _ hz => ⟨ha.trans_le hz.1,hz.2⟩
    exact Measure.restrict_mono hsubset le_rfl
  have hs : ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod (volume : Measure ℝ), a₀ ≤ z.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono fun _ hz => hz.1
  filter_upwards [ae_mono hle hm,hs] with z hz hsz
  exact power_mass_window ha hsz (zero_lt_one.trans_le hq) hH (by positivity) (by positivity) hz

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- Uniform mass-sensitive interior q moment for the original stable
weak solution, for every q in the original permitted range. -/
theorem stable_predictable_window_mass (h : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) (hqα : q < α.val) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hmul := mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling α.val γ := div_pos (by linarith [α.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound α γ q := ENNReal.toReal_nonneg
  exact predictable_window_mass h.paths (stable_smoothed h hq hqα) hk hg0 h.admissible.2.le hc hq ht

/-- The same initial-mass-sensitive estimate for the original Gaussian
weak solution, with no small-time loss in its mass-independent term. -/
theorem gaussian_predictable_window_mass (h : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  exact predictable_window_mass h.paths (gaussian_smoothed h hq) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le ENNReal.toReal_nonneg hq ht

end SHEClosed.Actual
#print axioms SHEClosed.Actual.power_mass_window
#print axioms SHEClosed.Actual.predictable_window_mass
#print axioms SHEClosed.Actual.stable_predictable_window_mass
#print axioms SHEClosed.Actual.gaussian_predictable_window_mass

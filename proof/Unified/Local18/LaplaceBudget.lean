import Unified.Local18.RestartGap
import Unified.Local18.DyadicClock

/-! Remove localization before summing in the Laplace variable. The
drift is allowed to be extended nonnegative, and at each deterministic
time the equation supplies its finite value on that time's full set. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace Unified.Local18
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → ℝ≥0∞} {l α : ℝ}

def LaplaceTest (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (A : ℝ≥0 → Ω → ℝ≥0∞) (T : ℝ≥0) (l α : ℝ) : Prop :=
  ∃ (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ),
    M 0 = 0 ∧ Locally (fun Z => Martingale Z F P) F M P ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t => M t ω)) ∧
    ∀ t ≤ T, ∀ᵐ ω ∂P, ∃ d : ℝ≥0, A t ω = (d : ℝ≥0∞) ∧
      Real.exp (-(l * H t ω)) = Real.exp (-(l * H 0 ω)) + l^α * (M t ω + d)

theorem exponential_charge {x y z : ℝ} (hl : 0 < l) (hy : 0 ≤ y)
    (e : Real.exp (-(l*y)) = Real.exp (-(l*x)) + l^α * z) :
    z ≤ x * l^(1-α) := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le hy))
  rw [Real.rpow_sub hl,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hl α)]
  nlinarith [Real.add_one_le_exp (-(l*x))]

theorem laplace_budget [IsFiniteMeasure P] (hl : 0 < l) (hi : Integrable (H 0) P)
    (hn : ∀ t ≤ T, 0 ≤ᵐ[P] H t) (test : LaplaceTest P H A T l α) :
    (∫⁻ ω, A T ω ∂P) ≤ ENNReal.ofReal ((∫ ω, H 0 ω ∂P) * l^(1-α)) := by
  obtain ⟨F,M,h₀,hloc,rc,eq⟩ := test
  let B := fun ω => H 0 ω * l^(1-α)
  have dom (t) (ht : t ≤ T) : ∀ᵐ ω ∂P, ∃ d : ℝ≥0, A t ω = (d : ℝ≥0∞) ∧
      M t ω + d ≤ B ω := by
    filter_upwards [hn t ht,eq t ht] with ω hy h
    obtain ⟨d,he,h'⟩ := h
    exact ⟨d,he,exponential_charge hl hy h'⟩
  have hb (t) (ht : t ≤ T) : ∀ᵐ ω ∂P, M t ω ≤ B ω := by
    filter_upwards [dom t ht] with ω h
    obtain ⟨d,_,hs⟩ := h
    exact (le_add_of_nonneg_right d.coe_nonneg).trans hs
  rw [← integral_mul_const]
  refine le_trans (lintegral_mono_ae ?_) (restart_gap hloc h₀ (hi.mul_const _) rc hb)
  filter_upwards [dom T le_rfl] with ω h
  obtain ⟨d,he,h'⟩ := h
  rw [he,← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le'.mpr h')

theorem tilted_from_laplace {S : Type*} [MeasurableSpace S] {W : Measure S}
    {Y f : S → ℝ} {j K : ℝ} [IsFiniteMeasure P] (hl : 0 < l) (hk : 0 ≤ K)
    (hi : Integrable (H 0) P) (hn : ∀ t ≤ T, 0 ≤ᵐ[P] H t)
    (test : LaplaceTest P H A T l α) (mf : AEStronglyMeasurable (tilted Y f j l) W)
    (hy : ∀ᵐ z ∂W, 0 < Y z) (hf : 0 ≤ᵐ[W] f)
    (link : (∫⁻ z, ENNReal.ofReal (tilted Y f j l z) ∂W) ≤
      ENNReal.ofReal K * ∫⁻ ω, A T ω ∂P) :
    Integrable (tilted Y f j l) W ∧ (∫ z, tilted Y f j l z ∂W) ≤
      K * (∫ ω, H 0 ω ∂P) * l^(1-α) := by
  have hu : 0 ≤ᵐ[W] tilted Y f j l := by
    filter_upwards [hy,hf] with z hz hf'
    change 0 ≤ f z at hf'
    change 0 ≤ tilted Y f j l z
    unfold tilted
    positivity
  have h := link.trans (mul_le_mul_right (laplace_budget hl hi hn test) _)
  rw [← ENNReal.ofReal_mul hk,← mul_assoc] at h
  have i : Integrable (tilted Y f j l) W :=
    ⟨mf,(hasFiniteIntegral_iff_ofReal hu).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i hu] at h
  have hp := integral_nonneg_of_ae (hn 0 bot_le)
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h⟩

end Unified.Local18

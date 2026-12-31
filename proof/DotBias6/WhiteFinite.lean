import DotBias6.WhiteShift
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}

omit m in
theorem energy_dominated {H K : Theory05.Walsh.Field Ω} {T : ℝ≥0} {ω : Ω}
    {Z : ℝ≥0 → Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hz : ∀ t ≤ T, b ≤ Z t ω)
    (hn : ∀ t ω y, 0 ≤ H t ω y)
    (he : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ y ∂volume,
      K s.toNNReal ω y = √2 * Z s.toNNReal ω * H s.toNNReal ω y) :
    pathEnergy H T ω ≤ ENNReal.ofReal ((√2*b)⁻¹ ^ 2) * pathEnergy K T ω := by
  have hb' : 0 < √2*b := by positivity
  unfold pathEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with s hs ht
  have ht' : s.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht.1.le]
    exact ht.2
  unfold spatialEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs] with y hy
  have hle : H s.toNNReal ω y ≤ (√2*b)⁻¹ * K s.toNNReal ω y := by
    rw [le_inv_mul_iff₀ hb',hy]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hz _ ht') (Real.sqrt_nonneg _)) (hn _ _ _)
  rw [Real.eNorm_eq_ofReal (sq_nonneg _),Real.eNorm_eq_ofReal (sq_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hn _ _ _) hle 2)

theorem white_relative_finite
    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0) :
    let R := whiteRelative A ξ γ X Y u v
    let Q := Bias.law P (ratio X Y d) T
    PredictableField F R ∧ (∀ t ω y, 0 ≤ R t ω y) ∧
    ∀ᵐ ω ∂Q, pathEnergy R T ω ≠ ∞ := by
  intro R Q
  obtain ⟨hp,hn,hr⟩ := white_shift_identity hx hy ho hd he T
  obtain ⟨p,l,_⟩ := white_driver_identity hx hy hd he
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨hp,hn,?_⟩
  filter_upwards [hr,(l T).filter_mono hac.ae_le] with ω h hf
  obtain ⟨b,hb,hz,heq⟩ := h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (energy_dominated hb hz hn heq)

def whiteShiftField (R : Theory05.Walsh.Field Ω) : Theory05.Walsh.Field Ω :=
  fun t ω y => √2 * R t ω y

omit m in
theorem shift_normalization (R H : Theory05.Walsh.Field Ω) (t : ℝ≥0) (ω : Ω) :
    √2 * cov H (whiteShiftField R) t ω = 2 * cov H R t ω := by
  unfold cov
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [readAt,whiteShiftField]
    have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (H z.1.toNNReal ω z.2 * R z.1.toNNReal ω z.2) * h

#check @white_relative_finite
#print axioms white_relative_finite
#print axioms shift_normalization
end DotBias6

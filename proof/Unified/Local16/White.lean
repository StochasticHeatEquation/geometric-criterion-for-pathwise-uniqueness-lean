import Unified.Local16.JumpTilt
import Unified.Paths
import SheTheorem.EnergyLocalization

/-!
The Gaussian endpoint in setting.tex is L₂ = √2 W. The Brownian tilt is
therefore amplitude / √2 against the standard noise. No stable index, mark
intensity or limiting interpretation at α = 2 occurs in this module.
-/

open MeasureTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.White

variable {δ N γ K : ℝ} {A : ℝ → ℝ} {S : Set ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}

def integrand (δ N γ : ℝ) (A : ℝ → ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
  amplitude δ N γ (A x) (u t ω x : ℝ) / Real.sqrt 2

theorem predictable (δ N γ : ℝ) (hm : Measurable A)
    (hu : Paths.PredictableField F.predictable u) :
    PredictableField F (integrand δ N γ A u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (u p.1.1 p.1.2 p.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hu
  exact (Measurable.ite (measurableSet_le h measurable_const)
    (((hm.comp measurable_snd).mul (h.pow_const (1 - γ))).div_const δ)
    measurable_const).div_const (Real.sqrt 2)

omit m in
theorem drift (δ N γ : ℝ) (A : ℝ → ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) :
    Real.sqrt 2 * (u t ω x : ℝ) ^ γ * integrand δ N γ A u t ω x =
      if (u t ω x : ℝ) ≤ N then A x * (u t ω x : ℝ) / δ else 0 := by
  rw [integrand, ← amplitude_drift δ N γ (A x) (NNReal.coe_nonneg (u t ω x)),
    mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

omit m in
theorem square (δ N γ : ℝ) (A : ℝ → ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) :
    integrand δ N γ A u t ω x ^ 2 = amplitude δ N γ (A x) (u t ω x : ℝ) ^ 2 / 2 := by
  rw [integrand, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def cap (δ N γ K : ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bound δ N γ K ^ 2 / 2) * volume S

omit m in
theorem square_rate (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : 1 / 2 ≤ γ ∧ γ < 1)
    (hS : MeasurableSet S) (supp : Function.support A ⊆ S) (hA : ∀ y, |A y| ≤ K)
    (u : Paths.Field Ω) (ω : Ω) (s : ℝ) :
    spatialEnergy (integrand δ N γ A u) ω s ≤ cap δ N γ K S := by
  let B := bound δ N γ K ^ 2 / 2
  have he : cap δ N γ K S = ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal B) x := by
    rw [lintegral_indicator hS, setLIntegral_const]
    rfl
  rw [he, spatialEnergy]
  apply lintegral_mono
  intro x
  dsimp only
  rw [Real.eNorm_of_nonneg (sq_nonneg _), square]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    have h := amplitude_le hδ hN hγ.2 (hA x) (NNReal.coe_nonneg (u s.toNNReal ω x))
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    exact div_le_div_of_nonneg_right h' (by norm_num)
  · have hz : A x = 0 := by
      by_contra hn
      exact hx (supp hn)
    simp [amplitude, hz, hx]

omit m in
theorem path_bound (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : 1 / 2 ≤ γ ∧ γ < 1)
    (hS : MeasurableSet S) (supp : Function.support A ⊆ S) (hA : ∀ y, |A y| ≤ K)
    (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :
    pathEnergy (integrand δ N γ A u) T ω ≤ cap δ N γ K S * ENNReal.ofReal T := by
  unfold pathEnergy
  refine (lintegral_mono (square_rate hδ hN hγ hS supp hA u ω)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

theorem locally_square (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : 1 / 2 ≤ γ ∧ γ < 1)
    (hS : MeasurableSet S) (hs : volume S ≠ ∞) (supp : Function.support A ⊆ S)
    (hA : ∀ y, |A y| ≤ K) (u : Paths.Field Ω) (P : Measure Ω) :
    LocallySquareIntegrable P (integrand δ N γ A u) :=
  fun T => ae_of_all _ fun ω => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs) ENNReal.ofReal_ne_top)
    (path_bound hδ hN hγ hS supp hA u T ω)

end Unified.Local16.White

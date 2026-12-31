import Unified.Local17.TimeChange
import Actual.Scheme

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Gaussian Unified.Local17.Zoom
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge.ScaleScheme

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {T : ℝ≥0} {γ α β : ℝ} {B : ℝ → ℝ≥0∞}

def pre (T : ℝ≥0) (x : ℝ) (A : Set ℝ) := (fun y => x+Real.sqrt T*y) ⁻¹' A

theorem pre_interval (T : ℝ≥0) (x : ℝ) {A : Set ℝ} (h : OrdConnected A) :
    OrdConnected (pre T x A) := by
  constructor
  intro a ha b hb z hz
  exact h.out (show x+Real.sqrt T*a ∈ A from ha) (show x+Real.sqrt T*b ∈ A from hb)
    (show x+Real.sqrt T*z ∈ Icc _ _ from
      ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.1 (Real.sqrt_nonneg _)),
       add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 (Real.sqrt_nonneg _))⟩)

theorem pre_bounded (ht : 0 < T) (x : ℝ) {A : Set ℝ} (h : Bornology.IsBounded A) :
    Bornology.IsBounded (pre T x A) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  obtain ⟨a,ha⟩ := h.bddBelow
  obtain ⟨b,hb⟩ := h.bddAbove
  refine isBounded_iff_bddBelow_bddAbove.mpr ⟨⟨(a-x)/Real.sqrt T,?_⟩,⟨(b-x)/Real.sqrt T,?_⟩⟩
  · intro y hy
    exact (div_le_iff₀' hs).mpr (by linarith [ha (show x+Real.sqrt T*y ∈ A from hy)])
  · intro y hy
    exact (le_div_iff₀' hs).mpr (by linarith [hb (show x+Real.sqrt T*y ∈ A from hy)])

/-- The transformed shift stays positive and the interval constraints hold for every positive T. -/
def zoom (ht : 0 < T) (k x : ℝ) (b : Scheme α) : Scheme α :=
  match b with
  | .power => .power
  | .regularized ξ hξ A hi hb hf =>
    .regularized ((T:ℝ)^(-k)*ξ) (mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _) hξ)
      (pre T x A) (pre_interval T x hi) (fun he => pre_bounded ht x (hb he))
      (fun he => by rw [hf he]; exact preimage_univ)

theorem shift (ht : 0 < T) (k ξ : ℝ) : (T:ℝ)^(-k)*ξ = ξ / (T:ℝ)^k := by
  rw [Real.rpow_neg (NNReal.coe_pos.mpr ht).le,div_eq_mul_inv,mul_comm]

omit m in
theorem amp (ht : 0 < T) (k x : ℝ) (b : Scheme α) (γ : ℝ) (u : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (z : ℝ) :
    (amplitude (zoom ht k x b) γ (field T k x u) s w z : ℝ) =
      ((T:ℝ)^(-k))^γ * (amplitude b γ u (T*s) w (x+Real.sqrt T*z) : ℝ) := by
  have hp := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) (-k)
  have hc := Real.rpow_nonneg hp.le γ
  cases b with
  | power =>
    simp only [zoom,amplitude,Real.coe_toNNReal' ,field_coe ht,Real.mul_rpow hp.le
      (NNReal.coe_nonneg _),mul_max_of_nonneg _ _ hc,mul_zero]
  | regularized ξ hξ A hi hb hf =>
    by_cases hz : x+Real.sqrt T*z ∈ A
    · simp only [zoom,amplitude,pre,mem_preimage,hz,ite_true,Real.coe_toNNReal',field_coe ht,
        ← mul_add,Real.mul_rpow hp.le (add_nonneg (NNReal.coe_nonneg _) hξ.le),
        Real.mul_rpow hp.le hξ.le,← mul_sub,mul_max_of_nonneg _ _ hc,mul_zero]
    · simp [zoom,amplitude,pre,hz]

end Dot03Bridge.ScaleScheme
#check Dot03Bridge.ScaleScheme.zoom
#check Dot03Bridge.ScaleScheme.amp
#print axioms Dot03Bridge.ScaleScheme.pre_interval
#print axioms Dot03Bridge.ScaleScheme.pre_bounded
#print axioms Dot03Bridge.ScaleScheme.shift
#print axioms Dot03Bridge.ScaleScheme.amp

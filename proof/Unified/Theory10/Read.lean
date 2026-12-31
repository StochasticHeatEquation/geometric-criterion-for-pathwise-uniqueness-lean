import Unified.Theory10.Killed

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {φ : ℝ≥0 × ℝ → E} {C : ℝ}

def backward (c : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ≥0 × ℝ → E)
    (ω : Ω) (p : ℝ≥0 × ℝ) (z : ℝ) := (c p.1 ω p.2 * z) • φ p

include hc in
omit [F.IsRightContinuous] [SecondCountableTopology E] in
theorem backward_pred (hp : PredictableField F u) (hφ : Measurable φ) :
    Pred F (stateRead (backward c φ) u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (Picard.predictable_time (F := F)).comp measurable_fst
  exact (Measurable.mul hc.pred hp).smul (hφ.comp (ht.prodMk measurable_snd))

include hc in
omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem backward_sq (hp : PredictableField F u) (hf : Square P T univ u)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C) :
    Square P T U (stateRead (backward c φ) u) := by
  have he := vec_meas (backward_pred hc hp hφ)
  filter_upwards [hf] with ω hw
  have hl : box T U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
  have hm : Measurable (vecTest (stateRead (backward c φ) u) ω) :=
    he.comp measurable_prodMk_left
  refine ((hw.mono_measure hl).norm.const_mul (L*C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [vecTest,stateRead,backward,norm_smul,norm_mul]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hc.bound _ _ _) (hC _) (norm_nonneg _) hc.nonneg)
    (norm_nonneg _)

include hu hb hm hc in
theorem bounded_states [CompleteSpace E] {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E)
    (hr : M ≤ R) (hx : Capped D A T U M c u G) (hy : Capped D A T U R c v G)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C) {I J : ℝ≥0 → Ω → E}
    (hi : Jump b D (stateRead (backward c φ) u) 0 T (bandSet U (Ioc 0 M)) I)
    (hj : Jump b D (stateRead (backward c φ) v) 0 T (bandSet U (Ioc 0 R)) J)
    {X Y Z : Ω → E}
    (ex : ∀ᵐ ω ∂P, X ω = Z ω + I T ω - vectorDrift a T U M (stateRead (backward c φ) u) ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + J T ω - vectorDrift a T U R (stateRead (backward c φ) v) ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) :=
  hilbert_states D hu hb hm A hc b hr hx hy (backward c φ)
    (backward_pred hc hx.1 hφ) (backward_sq hc hx.1 hx.2.1 hφ hC)
    (backward_pred hc hy.1 hφ) (backward_sq hc hy.1 hy.2.1 hφ hC) hi hj ex ey

end Unified.Theory10
#print axioms Unified.Theory10.bounded_states

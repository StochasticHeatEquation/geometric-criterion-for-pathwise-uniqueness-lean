import Unified.Theory10.MassRead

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
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
variable {Z X Y : Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ}

/-- Scalar capped mild pairing, with the upper-tail potential subtracted. -/
def PairAt (U : Set ℝ) (S : ℝ≥0) (M : ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (Z : Ω → ℝ) (I : ℝ≥0 → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  Compensated D (markPart S U (Ioc 0 M) (scalarRead (backward c f) u)) I ∧
    ∀ᵐ ω ∂P, X ω = Z ω + I S ω - tailDrift a S U M (scalarRead (backward c f) u) ω

include hc in
omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem read_pred (hp : PredictableField F u) (hf : Measurable f) :
    testPred F (scalarRead (backward c f) u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      stateRead (backward c f) u p.1.1 p.1.2 p.2) := backward_pred hc hp hf
  exact h.comp (measurable_fst.prodMk measurable_snd.fst)

include hu hb hc in
theorem build_pair (hS : S ≤ T) (hx : Capped D A T U M c u G)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (hz : Measurable[F S] Z) :
    ∃ I X, Jump realBasis D (stateRead (backward c f) u) 0 S (bandSet U (Ioc 0 M)) I ∧
      Measurable[F S] X ∧ PairAt D U S M f c u Z I X := by
  have h := restrict_cap D A hx hS
  have hp := backward_pred hc hx.1 hf
  have hs : ∀ s ω y, y ∉ U → stateRead (backward c f) u s ω y = 0 := by
    intro s ω y hy
    simp [stateRead,backward,hc.supp _ _ _ hy]
  obtain ⟨K,hK⟩ := jump_exists realBasis D hp
    (show MeasurableSet (bandSet U (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc))
    (jump_clock hu hb a hs (backward_sq hc h.1 h.2.1 hf hB))
  refine ⟨K,fun ω => Z ω + K S ω - vectorDrift a S U M (stateRead (backward c f) u) ω,
    hK,(hz.add (hK.1 S)).sub (drift_read_meas hp a S M hu),?_,ae_of_all _ fun _ => rfl⟩
  exact real_jump D (show Ioc 0 M ⊆ Ioi 0 from fun _ h => h.1) hK

include hu hb hm hc in
theorem compare_pair (hS : S ≤ T) (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B)
    (hi : PairAt D U S M f c u Z I X) (hj : PairAt D U S R f c v Z J Y) :
    X =ᵐ[capMeasure D (upperBand a S hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) := by
  have h := restrict_cap D A hx hS
  have k := restrict_cap D A hy hS
  exact scalar_states D hu hb hm A hc hr h k (backward c f)
    (read_pred hc h.1 hf) (backward_sq hc h.1 h.2.1 hf hB)
    (read_pred hc k.1 hf) (backward_sq hc k.1 k.2.1 hf hB) hi.1 hj.1 hi.2 hj.2

include hu hb hm hc in
theorem heat_pair_compare (hS : S ≤ T) (hr : M ≤ R) (hx : Capped D freeHeat T U M c u G)
    (hy : Capped D freeHeat T U R c v G) (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (hi : PairAt D U S M (heatTest S φ) c u Z I X)
    (hj : PairAt D U S R (heatTest S φ) c v Z J Y) :
    X =ᵐ[capMeasure D (upperBand a S hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) :=
  compare_pair D hu hb hm freeHeat hc hS hr hx hy (heatTest_meas S hφ)
    (heatTest_bound S hφ hB) hi hj

end Unified.Theory10

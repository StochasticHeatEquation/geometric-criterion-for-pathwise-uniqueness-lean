import Unified.Theory10.FinalRead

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
open Classical

def usable (σ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (i : ℕ) (ω : Ω) : Prop :=
  (T : WithTop ℝ≥0) < σ i ω ∨ ¬ ∃ j, (T : WithTop ℝ≥0) < σ j ω

omit m in
theorem usable_exists (σ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    ∃ i, usable σ T i ω := by
  by_cases he : ∃ j, (T : WithTop ℝ≥0) < σ j ω
  · exact ⟨he.choose,Or.inl he.choose_spec⟩
  exact ⟨0,Or.inr he⟩

/-- State choice uses the strict pre-mark event even though the density
patch uses the closed predictable interval. -/
def stateAt {E : Type*} (σ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (X : ℕ → Ω → E)
    (ω : Ω) := X (Nat.find (usable_exists σ T ω)) ω

omit [F.IsRightContinuous] in
theorem stateAt_meas {E : Type*} [MeasurableSpace E] {X : ℕ → Ω → E}
    (hx : ∀ i, Measurable[F T] (X i)) : Measurable[F T] (stateAt (capTime D hu hb) T X) := by
  let σ := capTime D hu hb
  have he (n : ℕ) : MeasurableSet[F T] {ω | (T : WithTop ℝ≥0) < σ n ω} := by
    have h : MeasurableSet[F T] {ω | σ n ω ≤ (T : WithTop ℝ≥0)} :=
      first_stopping D hu hb (show 0 < (n:ℝ) + 1 by positivity) T
    simpa only [Set.compl_ofPred,not_le] using h.compl
  have hq (n : ℕ) : MeasurableSet[F T] {ω | usable σ T n ω} := by
    convert (he n).union (MeasurableSet.iUnion he).compl using 1
    ext ω
    simp only [usable,mem_union,mem_compl_iff,mem_iUnion,mem_ofPred_eq]
  exact Measurable.find (f := X) (p := usable σ T) hx hq (usable_exists σ T)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem state_relation {E E' : Type*} {X : ℕ → Ω → E} {Y : ℕ → Ω → E'}
    (σ : ℕ → Ω → WithTop ℝ≥0) (T : ℝ≥0) (Rel : E → E' → Prop)
    (h : ∀ i, ∀ᵐ ω ∂P, Rel (X i ω) (Y i ω)) :
    ∀ᵐ ω ∂P, Rel (stateAt σ T X ω) (stateAt σ T Y ω) := by
  filter_upwards [ae_all_iff.mpr h] with ω hw using hw (Nat.find (usable_exists σ T ω))

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem patch_relation {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (σ : ℕ → Ω → WithTop ℝ≥0) (Rel : ℝ → ℝ → Prop) (hz : Rel 0 0)
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, Rel (H i p.1 ω p.2) (K i p.1 ω p.2)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, Rel (patch σ H p.1 ω p.2) (patch σ K p.1 ω p.2) := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  filter_upwards [ae_all_iff.mpr hw] with p hp
  simp only [patch,stopField]
  split
  · exact hp _
  exact hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ E) {φ : ℝ≥0 × ℝ → E} {C : ℝ}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {K : ℕ → ℝ≥0 → Ω → E} {X : ℕ → Ω → E} {Z : Ω → E}

include hu hb hc in
theorem least_state (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G)
    (hφ : Measurable φ) (hC : ∀ p, ‖φ p‖ ≤ C) (hmx : ∀ i, Measurable[F T] (X i))
    (hi : ∀ i, Jump b D (stateRead (backward c φ) (H i)) 0 T (bandSet U (Ioc 0 (i + 1 : ℝ))) (K i))
    (ex : ∀ i, ∀ᵐ ω ∂P, X i ω = Z ω + K i T ω -
      vectorDrift a T U (i + 1 : ℝ) (stateRead (backward c φ) (H i)) ω) :
    Measurable[F T] (stateAt (capTime D hu hb) T X) ∧
    ∃ J, Jump b D (stateRead (backward c φ) (patch (capTime D hu hb) H))
        0 T (bandSet U (Ioi 0)) J ∧
      (∀ᵐ ω ∂P, stateAt (capTime D hu hb) T X ω = Z ω + J T ω) ∧
      ∀ᵐ ω ∂P, ∀ i, (T : WithTop ℝ≥0) < capTime D hu hb i ω →
        stateAt (capTime D hu hb) T X ω = X i ω := by
  have hy := patch_full D hu hb A hc h
  obtain ⟨J,_,hJ,_⟩ := full_state_exists D hu hb A hc b hy hφ hC
    (Z := fun _ => (0:E)) measurable_const
  have he (i : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < capTime D hu hb i ω →
      X i ω = Z ω + J T ω :=
    (cap_full_state D hu hb (by positivity : 0 < (i:ℝ) + 1) A hc b
      (h i) hy hφ hC (hi i) hJ (ex i) (Y := fun ω => Z ω + J T ω) (ae_of_all _ fun _ => rfl)).2
  have hw : ∀ᵐ ω ∂P, stateAt (capTime D hu hb) T X ω = Z ω + J T ω := by
    filter_upwards [cover_time D hu hb T,ae_all_iff.mpr he] with ω ht hω
    exact hω _ ((Nat.find_spec (usable_exists (capTime D hu hb) T ω)).resolve_right
      (fun hn => hn ht.exists))
  refine ⟨stateAt_meas D hu hb hmx,J,hJ,hw,?_⟩
  filter_upwards [hw,ae_all_iff.mpr he] with ω eq hω using
    fun i h' => eq.trans (hω i h').symm

end Unified.Theory10
#print axioms Unified.Theory10.least_state

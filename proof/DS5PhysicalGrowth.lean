import DS5ActualGrowth

/-! Ordered growth as a statement solely about two physical solutions.
    The spatial window may depend on the dyadic index. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong SheTheorem
open Unified.Theory07.Killing
open DS5.Success
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.PairFive.Restart (Seed CenterRoom)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Ordered
set_option maxHeartbeats 1600000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u v
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
  {x y : State} {E : Type} [MeasurableSpace E] {f : Reader E} {N : Ω → E}
  {ρ : Measure E} {L : Laws E} [IsMarkovKernel L]
  {α γ k c C H R m ξ₀ r₀ : ℝ} {J : ℕ} {j : Stable.Index}

abbrev Estimate (α : ℝ) := Fixed α → ℝ → State → State → ℝ → ℕ → ℝ → ℝ → Prop

def PhysicalGrowth (est : Estimate α) (γ c C k H : ℝ) : Prop :=
  ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ J : ℕ, s J ≤ η →
    ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 < r ∧
      ∀ b : Fixed α, b.ξ ≤ ξ₀ → Icc (-r) r ⊆ b.A →
      ∀ (x y : State) (m : ℝ) (π : Measure ℝ),
        admissibleStart c C k J x y m π → est b γ x y m J H R

def CenteredGrowth (est : Estimate α) (reg : Fixed α) (γ ξ₀ r₀ k c C H R : ℝ)
    (J : ℕ) : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → CenterRoom reg t ξ₀ r₀ →
    ∀ (x y : State) (m : ℝ) (π : Measure ℝ),
      Seed t k (k+1/2) c C (s J) x y π m → est reg γ x y m J H R

theorem white_bound (h : PhysicalGrowth WhiteEstimate γ c C k H) :
    Growth (whiteMaps γ) c C k H := by
  obtain ⟨R,η,hR,hη,raw⟩ := h
  refine ⟨R,η,hR,hη,?_⟩
  intro J hJ
  obtain ⟨ξ₀,r,hξ,hr,use⟩ := raw J hJ
  refine ⟨ξ₀,r,hξ,hr,?_⟩
  intro ξ U hp le sub ρ f hf x y m π init
  obtain ⟨rfl,hp',L,ml,rep⟩ := hf
  let b : Fixed 2 :=
    ⟨ξ,hp',univ,ordConnected_univ,fun h => False.elim (lt_irrefl _ h),fun _ => rfl⟩
  exact white_pair (reg:=b) rep (massOrder init.2.2.1) init.1
    (use b le sub x y m π init)

theorem mark_bound (h : PhysicalGrowth (MarkEstimate j) γ c C k H) :
    Growth (markMaps j γ) c C k H := by
  obtain ⟨R,η,hR,hη,raw⟩ := h
  refine ⟨R,η,hR,hη,?_⟩
  intro J hJ
  obtain ⟨ξ₀,r,hξ,hr,use⟩ := raw J hJ
  refine ⟨ξ₀,r,hξ,hr,?_⟩
  intro ξ U hp le sub ρ f hf x y m π init
  obtain ⟨hp',ha,hb,L,ml,rep⟩ := hf
  let b : Fixed j.val :=
    ⟨ξ,hp',U,ha,fun _ => hb,fun h => False.elim (j.property.2.ne h)⟩
  exact mark_pair (j:=j) (reg:=b) rep (massOrder init.2.2.1) init.1
    (use b le sub x y m π init)

theorem white_center {reg : Fixed 2}
    (h : CenteredGrowth WhiteEstimate reg γ ξ₀ r₀ k c C H R J) :
    DS5.Cut.DeterministicGrowth (WhiteLaw.{0} reg.regular γ) reg ξ₀ r₀ k c C H R J := by
  intro ρ pr L mk f rep t ht room x y m π init
  exact white_pair (reg:=reg) rep (massOrder init.2.2.2.2.1) init.1
    (h t ht room x y m π init)

theorem mark_center {reg : Fixed j.val}
    (h : CenteredGrowth (MarkEstimate j) reg γ ξ₀ r₀ k c C H R J) :
    DS5.Cut.DeterministicGrowth (MarkedLaw.{0} (α:=j) reg.regular γ) reg ξ₀ r₀ k c C H R J := by
  intro ρ pr L mk f rep t ht room x y m π init
  exact mark_pair (j:=j) (reg:=reg) rep (massOrder init.2.2.2.2.1) init.1
    (h t ht room x y m π init)

variable {Ξ : Type v} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {q : ℝ}

theorem white_transfer (hW : IsBrownianReal W Q) (hc : 0 < c) (hC : c ≤ C)
    (hq : 2 < q) (hH : 0 ≤ H) (h : PhysicalGrowth WhiteEstimate γ (c/2) C k H) :
    UniformSuccess.{u,v} (whiteMaps γ) W Q c C k H q :=
  uniform_success _ hW hc hC hq hH (white_bound h)

theorem mark_transfer (hW : IsBrownianReal W Q) (hc : 0 < c) (hC : c ≤ C)
    (hq : 2 < q) (hH : 0 ≤ H) (h : PhysicalGrowth (MarkEstimate j) γ (c/2) C k H) :
    UniformSuccess.{u,v} (markMaps j γ) W Q c C k H q :=
  uniform_success _ hW hc hC hq hH (mark_bound h)

#print axioms white_bound
#print axioms mark_bound
#print axioms white_center
#print axioms mark_center
#print axioms white_transfer
#print axioms mark_transfer
end DS5.Ordered

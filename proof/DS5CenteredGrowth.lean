import DS5MovePaths

/-! The prescribed origin estimate suffices at each grid center.
    Both paths are translated by the same map and use the same driver.
    The constants are chosen before the label and its center. -/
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

open Unified.Local17 Unified.Local17.Zoom
open Unified.Local17.Physical (focus focus_meas)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {μ : State} {X Y : Paths.Process Ω} {u : Paths.Field Ω}


open SHEUnified.PairFive.Restart (centered)
open DS5.Cut (DeterministicGrowth)
open G23.JointLaw (Space)

theorem seed_zero {a : ℝ} {π : Measure ℝ} (hC : 0 ≤ C)
    (seed : Seed a k (k+1/2) c C (s J) x y π m) :
    admissibleStart c C k J (focus 1 0 a x) (focus 1 0 a y) m (centered a π) := by
  obtain ⟨pr,eq⟩ := seed.center
  obtain ⟨pos,lo,hi,_,_,h4,ht⟩ := seed
  obtain ⟨ip,bp⟩ := DS5.Cut.fourth_bound hC h4
  refine ⟨pos,pr,?_,lo,hi,ip,bp,?_⟩
  · rw [as_measure,as_measure]; exact eq
  · intro l hl
    rw [as_measure]
    exact ht l hl.1 hl.2

abbrev unitSpace (S : Space.{0}) : Space.{0} where
  Ω := S.Ω
  m := S.m
  P := S.P
  prob := S.prob
  ℱ := changed S.ℱ (show (0:ℝ≥0) < 1 from one_pos)
  complete := inferInstance
  rc := inferInstance

theorem white_at {reg : Fixed 2} (a : ℝ)
    (est : WhiteEstimate (move reg a) γ (focus 1 0 a x) (focus 1 0 a y) m J H R) :
    WhiteEstimate reg γ x y m J H R := by
  intro S W X Y u v l r ord
  apply (same_tube a).mp
  exact est (unitSpace S) (noise W (show (0:ℝ≥0)<1 from one_pos) a) _ _ _ _
    (move_white (P:=S.P) a l) (move_white (P:=S.P) a r) (same_order a ord)

theorem mark_at {reg : Fixed j.val} (a : ℝ)
    (est : MarkEstimate j (move reg a) γ (focus 1 0 a x) (focus 1 0 a y) m J H R) :
    MarkEstimate j reg γ x y m J H R := by
  intro S D X Y u v l r ord
  apply (same_tube a).mp
  exact est (unitSpace S) (Jump.scaledPRM D (show (0:ℝ≥0)<1 from one_pos) a) _ _ _ _
    (move_marked (P:=S.P) a l) (move_marked (P:=S.P) a r) (same_order a ord)

theorem translated {est : Estimate α} (hα : α ≤ 2) (hC : 0 ≤ C)
    (invariant : ∀ {reg : Fixed α} {x y : State} {m : ℝ} {J : ℕ} {R : ℝ} (a : ℝ),
      est (move reg a) γ (focus 1 0 a x) (focus 1 0 a y) m J H R →
      est reg γ x y m J H R)
    (g : PhysicalGrowth est γ c C k H) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ J : ℕ, s J ≤ η →
      ∃ ξ₀ r₀ : ℝ, 0 < ξ₀ ∧ 0 < r₀ ∧ ∀ reg : Fixed α,
        CenteredGrowth est reg γ ξ₀ r₀ k c C H R J := by
  obtain ⟨R,η,hr,hη,ok⟩ := g
  refine ⟨R,η,hr,hη,?_⟩
  intro J hj
  obtain ⟨ξ₀,r₀,hx,hy,use⟩ := ok J hj
  refine ⟨ξ₀,r₀,hx,hy,?_⟩
  intro reg a _ room x y m π seed
  have active : Icc (-r₀) r₀ ⊆ (move reg a).A := by
    rcases hα.eq_or_lt with e|e
    · rw [(move reg a).full e]; exact subset_univ _
    · exact room.2.2.1 e
  exact invariant a (use (move reg a) room.2.1 active _ _ m _ (seed_zero hC seed))

theorem white_thresholds (hC : 0 ≤ C)
    (g : PhysicalGrowth WhiteEstimate γ c C k H) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ J : ℕ, s J ≤ η →
      ∃ ξ₀ r₀ : ℝ, 0 < ξ₀ ∧ 0 < r₀ ∧ ∀ reg : Fixed 2,
        DeterministicGrowth (WhiteLaw.{0} reg.regular γ) reg ξ₀ r₀ k c C H R J := by
  obtain ⟨R,η,hr,hη,ok⟩ := translated le_rfl hC white_at g
  refine ⟨R,η,hr,hη,?_⟩
  intro J hj
  obtain ⟨ξ₀,r₀,hx,hy,use⟩ := ok J hj
  exact ⟨ξ₀,r₀,hx,hy,fun reg => white_center (use reg)⟩

theorem mark_thresholds (hC : 0 ≤ C)
    (g : PhysicalGrowth (MarkEstimate j) γ c C k H) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ J : ℕ, s J ≤ η →
      ∃ ξ₀ r₀ : ℝ, 0 < ξ₀ ∧ 0 < r₀ ∧ ∀ reg : Fixed j.val,
        DeterministicGrowth (MarkedLaw.{0} (α:=j) reg.regular γ) reg ξ₀ r₀ k c C H R J := by
  obtain ⟨R,η,hr,hη,ok⟩ := translated j.property.2.le hC (mark_at (j:=j)) g
  refine ⟨R,η,hr,hη,?_⟩
  intro J hj
  obtain ⟨ξ₀,r₀,hx,hy,use⟩ := ok J hj
  exact ⟨ξ₀,r₀,hx,hy,fun reg => mark_center (use reg)⟩

#print axioms seed_zero
#print axioms white_at
#print axioms mark_at
#print axioms translated
#print axioms white_thresholds
#print axioms mark_thresholds
end DS5.Ordered

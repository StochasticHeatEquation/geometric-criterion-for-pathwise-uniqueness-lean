import L43.SignedMass

/-! Both physical drivers, arbitrary finite table on the right,
and no source in the expanding killed interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Signed43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure Unified.Theory11.Restart43
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open FiniteTable
variable {R : Noise45 Ω} {A : Calendar45} {W : WhiteNoise P F}
    {C : SegmentLaw Ω} {E : Stage → ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}

open Unified.Theory11.White43

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem empty_graph : InGraph P T (noneInserted F) G :=
  ae_of_all _ fun _ i => Fin.elim0 i

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem empty_below (B' : Inserts F j) :
    OrderedImpulses P T (noneInserted F) B' := by
  filter_upwards with ω s _ _
  simp only [impulseAt,Finset.univ_eq_empty,Finset.sum_empty,FiniteMeasure.toMeasure_zero]
  exact bot_le

include hu hb in
theorem stable_table_mass (plan : Plan G steps T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (B' : Inserts F j) :
    ∃ u v X Y, StableEvolution D none T c v ν (.inserted .empty B') Y ∧
      Scheduled F P G steps T (tableLaw D c (noneInserted F))
        (withLoad D c (tableLoad (noneInserted F))) u v ξ X Y ∧
      (∀ᵐ ω ∂P, throughAtoms (D.N ω) univ T u v ω) ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        MassLaw P F (stable45 D) G steps T c u ξ X) := by
  obtain ⟨u,v,X,Y,hv,g,_,hm,_⟩ := expanded D hu hb plan pc hL hbound hx hy hi hs
    empty_graph (empty_below B')
  rw [empty_opening] at g
  exact ⟨u,v,X,Y,hv,g,hm,stable_regular D plan pc g (empty_load steps)⟩

theorem white_table_mass (W : WhiteNoise P F) (plan : Plan G steps T)
    (hz : ∀ z ∈ steps, z.domain.1 < z.domain.2)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) (hi : under P ξ ν)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (B' : Inserts F j) :
    ∃ u v X Y, WhiteTable W T valid_line45 ν B' c v ∧ states W T valid_line45 ν B' c v Y ∧
      Scheduled F P G steps T (whiteLaw W c (noneInserted F))
        (WhiteLoad W c (tableLoad (noneInserted F))) u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P 2 T c v →
        MassLaw P F (WhiteRead45 W) G steps T c u ξ X) := by
  obtain ⟨u,v,X,Y,hv,hY,g,_⟩ := common_white_tables W plan hz pc hL hc hx hy hi hs
    empty_graph (empty_below B')
  rw [empty_opening] at g
  exact ⟨u,v,X,Y,hv,hY,g,white_regular plan pc g (empty_load steps)⟩

end Unified.Theory11.Signed43

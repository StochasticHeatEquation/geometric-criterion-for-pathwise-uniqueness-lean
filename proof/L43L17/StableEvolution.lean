import L43L17.Ready
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}


theorem killed_stable (D : MarkedPRM α P F) (p : Origin Ω K q j) (hq : 2 < q)
    (hd : Measurable[F p.t] p.δ) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (pc : PredictableField (after F p.t) d) (hL : 0 ≤ L)
    (bc : ∀ᵐ z ∂P, ∀ᵐ t ∂box (2-p.t) univ,
      0 ≤ d t.1 z t.2 ∧ d t.1 z t.2 ≤ L ∧ (t.2 ∉ U → d t.1 z t.2 = 0)) :
    let D' := Shift.prm D p.t
    let Z := noneInserted (after F p.t)
    ∃ steps u b X Y,
      StableEvolution D' none (2-p.t) d b p.δ .empty Y ∧
      Scheduled (after F p.t) P (sealed p) steps (2-p.t)
        (tableLaw D' d Z) (withLoad D' d (tableLoad Z)) u b (initial p) X Y ∧
      (Integrable (fun z => ((p.δ z).mass : ℝ)) P →
        Root45 P α.val (2-p.t) d b →
        ∃ J, Ready p P F (stable45 D') steps d u b X Y J) := by
  intro D' Z
  obtain ⟨steps,hp,_⟩ := stages p hq
  have hy : Measurable[after F p.t 0] p.δ := by rw [after,Shift.const,add_zero]; exact hd
  have hg : InGraph P (2-p.t) Z (sealed p) :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have ho : OrderedImpulses P (2-p.t) Z Z := ae_of_all _ fun _ _ _ _ => le_rfl
  obtain ⟨u,b,X,Y,hyb,g,_,_,_,_,h,_⟩ := linear_stable_tables D' hu hb hp pc hL bc
    (initial_known hd) hy (start_under p P) (ae_of_all _ (sealed_start p)) hg ho
  rw [Signed43.empty_opening] at g h
  have free := no_table D' hyb
  refine ⟨steps,u,b,X,Y,free,g,fun hi hr => ?_⟩
  have law := h (Signed43.empty_load _) (start_integrable hd hi) hr
  obtain ⟨A,check,_⟩ := id law
  obtain ⟨J,upper⟩ := stable_dom45 free check.regular g.measures g.fields hr
  exact ⟨J,law,upper,(free_initial D' free).mono fun _ hz => by simp [RegularizedBounds.mass,hz]⟩

end DS5.RealRows.Same43

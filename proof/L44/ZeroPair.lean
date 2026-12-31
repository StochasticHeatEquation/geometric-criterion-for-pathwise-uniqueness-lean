import L44.RawRows
import L44.CanonicalCuts
import L43.MassRead62

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

open Unified.Theory10.Window (stable45 Root45)
open Unified.Theory11.Merge43 (Backward stable_no_source)

variable [F.IsComplete P] [F.IsRightContinuous]

def EmptyVariation (I : ℝ × ℝ) (T : ℝ≥0) (U : Set ℝ) (L : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ) :=
  Variation D ((openInterval I).density Wiener) ((openInterval I).test Wiener) T U L c 0 ∧
    Variation D freeK heatTest T U L c 0

include hu hb hc in
theorem zero_pair (hn : ∀ t ω x, 0 ≤ c t ω x)
    (h : EmptyVariation D I T U L c) : ZeroOrder D I T U c :=
  zero_of_variation D hu hb hc hn h.1 h.2

include hu hb hc in
theorem no_source_of_variation {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
    (hp : Plan G steps T) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (base : EmptyVariation D (0,1) T U L c)
    (small : ∀ z ∈ steps, EmptyVariation (Shift.prm D z.cut) z.domain z.length U L (later z.cut c)) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧
      Run D G steps T U c u v ξ X Y ∧ Run D (canonicalGraph G steps) steps T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Backward P F (stable45 D) G steps T c u v ξ ν X Y) := by
  obtain ⟨u,v,X,Y,g,h,back⟩ := stable_no_source D hu hb hc hp hx hy h0 hs hn
    (zero_pair D hu hb hc hn base) (fun z hz =>
      zero_pair _ hu hb (later_multiplier z.cut hc) (fun _ _ _ => hn ..) (small z hz))
  exact ⟨u,v,X,Y,g,h,h.enlarge D (fun _ _ _ e => hp.canonicalNewCuts.larger e),back⟩

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.zero_pair
#print axioms Unified.DotTakeover.L44.no_source_of_variation

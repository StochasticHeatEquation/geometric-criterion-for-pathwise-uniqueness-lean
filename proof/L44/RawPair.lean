import L44.InputRep
import L44.Vector45Link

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

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hc in
theorem raw_killed (hd : 0 < δ) (hm : δ < M)
    (h : Band D (stableHeat (some I)) T U δ M c u
      ((openInterval I).initial Wiener ξ + (openInterval I).source Wiener q)) :
    RawField D ((openInterval I).density Wiener) T U δ M c u ξ q :=
  rawField_of_vector D hu hb hc hd h.1 h.2.1 ((openInterval I).density_meas Wiener)
    (killed_atom (openInterval I)) (force_killed I T ξ q)
    (from_vector_input D (physical_vector D hu hb hc _ T) hd hm h)

include hu hb hc in
theorem raw_free (hd : 0 < δ) (hm : δ < M)
    (h : Band D freeHeat T U δ M c u (startFlow ξ + sourceFlow q)) :
    RawField D freeK T U δ M c u ξ q :=
  rawField_of_vector D hu hb hc hd h.1 h.2.1 free_meas free_atom (force_free T ξ q)
    (from_vector_input D (physical_vector D hu hb hc _ T) hd hm h)

include hu hb hc in
theorem finite_of_variation (hn : ∀ t ω x, 0 ≤ c t ω x)
    (data : PairData F P I T ξ ν q r)
    (left : Variation D ((openInterval I).density Wiener) ((openInterval I).test Wiener)
      T U L c q)
    (right : Variation D freeK heatTest T U L c r) :
    FiniteOrder D I T U c ξ ν q r := by
  intro M δ hd hm u v x y
  obtain ⟨hl,hl'⟩ := left M δ hd hm u ξ x.1 x.2.1 (raw_killed D hu hb hc hd hm x)
  obtain ⟨hr,hr'⟩ := right M δ hd hm v ν y.1 y.2.1 (raw_free D hu hb hc hd hm y)
  exact terminal_order D hu hb hc hd hn data x.1 y.1 y.2.1 (hr.mono fun _ h => h.1)
    (history_from_fields D hu hb hc hd hn data y.1 y.2.1 hl hr) hl' hr'

include hu hb hc in
theorem zero_of_variation (hn : ∀ t ω x, 0 ≤ c t ω x)
    (left : Variation D ((openInterval I).density Wiener) ((openInterval I).test Wiener)
      T U L c 0)
    (right : Variation D freeK heatTest T U L c 0) : ZeroOrder D I T U c := by
  intro ξ ν data _ _ _
  exact finite_of_variation D hu hb hc hn data left right

include hu hb hc in
theorem bounded_of_variation (hn : ∀ t ω x, 0 ≤ c t ω x)
    (left : ∀ q, Density F P T q →
      Variation D ((openInterval I).density Wiener) ((openInterval I).test Wiener) T U L c q)
    (right : ∀ r, Density F P T r → Variation D freeK heatTest T U L c r) :
    BoundedOrder D I T U c := by
  intro ξ ν q r data _ _ _
  exact finite_of_variation D hu hb hc hn data (left q data.left) (right r data.right)

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.raw_killed
#print axioms Unified.DotTakeover.L44.raw_free
#print axioms Unified.DotTakeover.L44.finite_of_variation
#print axioms Unified.DotTakeover.L44.zero_of_variation
#print axioms Unified.DotTakeover.L44.bounded_of_variation

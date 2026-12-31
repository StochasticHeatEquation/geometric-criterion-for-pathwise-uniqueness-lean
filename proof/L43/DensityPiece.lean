import L43.DensityPair

/-! Compare on the actual shifted window, then identify the right-hand
state with the given whole-line process by physical uniqueness. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 Unified.DotTakeover
open Unified.Theory11.BandClosure
open Unified.Theory10.Window
open Unified.Theory11.Merge43 (Backward)
open scoped Unified.Conv
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S s t l h : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Law Ω} {q r : Emission Ω} {I : ℝ × ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {G : Set (ℝ≥0 × ℝ)} {steps : List Stage} {X Y : ℝ≥0 → Law Ω}
    [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory07.Killing (Wiener)
open DensityCut
variable {z : Stage} {w : Field Ω} {Z : State Ω} {W : WhiteNoise P F}

include hu hb in
theorem density_piece (hl : z.last ≤ T) (fit : Fits G z)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (src : GraphSource F P T G q r)
    (g : StableEvolution D none T c v ν (originalSources (.density .empty r src.right)) Y)
    (hx : Measurable[F z.cut] ξ) (hi : under P ξ (Y z.cut)) (hs : onWindow P ξ z.domain) :
    ∃ w Z, Piece F P z (densityLaw D c q) v ξ Y w Z := by
  obtain ⟨hf,hr⟩ := density_restart D hu hb (l := z.cut) (h := z.length) hl pc hL hbound src.right g
  have hp : PredictableField (restart F z.cut) (rel z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  let data := src.segment hl fit hx (g.1 z.cut) hi hs
  obtain ⟨w,b,Z,Z',hw,hu',e,hZ,_⟩ := Signed43.density (Shift.prm D z.cut) hu hb data
    hp hL (later_bound hl hbound)
  obtain ⟨eq,es⟩ := hu'.2.2.2.2.2 z.length le_rfl (rel z.cut v)
    ⟨hf.1,hf.2.1,hf.2.2 _ le_rfl⟩
  refine ⟨w,Z,⟨data.left,hw⟩,hZ,hw.1,hw.2.1.1,hw.2.1.2.1,
    fun s hs => (hw.2.2.2.2.1 s hs).2,?_,?_⟩
  · filter_upwards [eq,e z.length le_rfl] with ω hω ea
    filter_upwards [hω,ea.2] with p ep eo
    rw [← ep]
    exact eo
  intro s hs
  filter_upwards [es s hs _ (hr s hs),e s hs] with ω eq' eo
  rw [← eq']
  exact eo.1

include hu hb in
theorem density_absolute (hl : z.last ≤ T)
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (hz : densityLaw D c q z (X z.cut) w Z)
    (hp : PredictableField F (appendAt z.cut u w))
    (hs : Square P z.last univ (appendAt z.cut u w)) :
    withLoad D c (densityLoad q) z (appendAt z.cut u w) (appendAt z.cut X Z) := by
  obtain ⟨hq,hw⟩ := hz
  refine absolute_forced D hu hb (X := X) (Z := Z) (O := z.domain) (E := densityLoad q z)
    (l := z.cut) (h := z.length) hl pc hL hbound hp hs ?_
  intro s _ he φ hm B hB
  simp only [density_shift]
  exact (hw.2.2.2.2.1 s he).1 φ hm B hB

end Unified.Theory11.Restart43

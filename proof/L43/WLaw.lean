import L43.WLoad

/-! A segment law on the actual noise together with its zero extension. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


variable {w : ScalarField Ω} {Z : State Ω}
    {O : Option (ℝ × ℝ)} {hO : ValidDomain O}

def WhiteTable (W : WhiteNoise P F) (T : ℝ≥0) {O : Option (ℝ × ℝ)}
    (hO : ValidDomain O) (ξ : Law Ω) (B : Inserts F n) (c v : ScalarField Ω) : Prop :=
  actual_prefix W T (spatialDomain O) (stableHeat O)
    (onD (spatialDomain O) c) v (white_start hO ξ B)

def whiteLaw (W : WhiteNoise P F) (c : ScalarField Ω) (B : Inserts F n) : SegmentLaw Ω :=
  fun z η w Z => ∃ hI : ValidDomain (some z.domain), ∃ d,
    WhiteTable (Shift.white W z.cut) z.length hI η (FiniteTable.window z.cut z.length B)
      (later z.cut c) d ∧
    states (Shift.white W z.cut) z.length hI η (FiniteTable.window z.cut z.length B)
      (later z.cut c) d Z ∧ w = onD (spatialDomain (some z.domain)) d

theorem white_support (hx : states W T hO ξ B c v X)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (ht : t ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(X t ω).toMeasure, x ∈ spatialDomain O := by
  have h : mixed_states W T hO ξ B 0 c v X := by
    refine ⟨hx.1,?_⟩
    intro s hs f hf
    have e : mix O s ξ B 0 = insertStart s (stableTest O s) ξ B := by
      funext φ ω
      simp [mix,sourceRead]
    rw [mixed_read,e]
    exact hx.2 s hs f hf
  exact h.support pc hL hc hv ht

theorem white_table_absolute (pc : PredictableField F c) (hL : 0 ≤ L)
    (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hz : whiteLaw W c B z (X z.cut) w Z)
    (hp : PredictableField F (appendAt z.cut u w))
    (hs : Square P z.last univ (appendAt z.cut u w)) :
    WhiteLoad W c (tableLoad B) z (appendAt z.cut u w) (appendAt z.cut X Z) := by
  obtain ⟨hI,d,hd,hZ,rfl⟩ := hz
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  refine white_absolute (X := X) (Z := Z) (K := tableLoad B) hI pc hL hc hp hs ?_ ?_
  · funext s ω y
    by_cases h : y ∈ spatialDomain (some z.domain) <;> simp [onD,h]
  intro s _ he φ hf
  obtain ⟨N,hN,en⟩ := hZ.formulas p hL b hd.1 he hf
  refine ⟨N,hN,?_⟩
  filter_upwards [en] with ω hw
  rw [tableLoad,killed_after _ _ he]
  exact hw

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_table_absolute

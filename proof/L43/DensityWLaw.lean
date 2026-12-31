import L43.DensityWMove

/-! The actual white equation at every local prefix and on the absolute clock. -/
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
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {steps : List Stage}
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


open DensityCut
variable {q r : Emission Ω} {O : Option (ℝ × ℝ)} {hO : ValidDomain O}
    {w : ScalarField Ω} {Z : State Ω}

def whiteDensityLaw (W : WhiteNoise P F) (c : ScalarField Ω) (q : Emission Ω) : SegmentLaw Ω :=
  fun z η w Z => ∃ hI : ValidDomain (some z.domain), ∃ d,
    evolves (Shift.white W z.cut) z.length hI η (noneInserted (restart F z.cut))
      (laterSource z.cut q) (later z.cut c) d ∧
    mixed_states (Shift.white W z.cut) z.length hI η (noneInserted (restart F z.cut))
      (laterSource z.cut q) (later z.cut c) d Z ∧ w = onD (spatialDomain (some z.domain)) d

theorem white_density_absolute
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hz : whiteDensityLaw W c q z (X z.cut) w Z)
    (hp : PredictableField F (appendAt z.cut u w))
    (hs : Square P z.last univ (appendAt z.cut u w)) :
    WhiteLoad W c (densityLoad q) z (appendAt z.cut u w) (appendAt z.cut X Z) := by
  obtain ⟨hI,d,hd,hZ,rfl⟩ := hz
  have p : PredictableField (restart F z.cut) (later z.cut c) :=
    Shift.realField (τ := fun _ => z.cut) (isStoppingTime_const F z.cut) pc
  have b : ∀ s ω y, ‖later z.cut c s ω y‖ ≤ L := fun s => hc (z.cut+s)
  refine white_absolute (X := X) (Z := Z) (K := densityLoad q) hI pc hL hc hp hs ?_ ?_
  · funext s ω y
    by_cases h : y ∈ spatialDomain (some z.domain) <;> simp [onD,h]
  intro s _ he φ hf
  obtain ⟨N,hN,en⟩ := hZ.formulas p hL b hd.1 he hf
  refine ⟨N,hN,?_⟩
  change ∀ᵐ ω ∂P, evaluate (Z s) φ ω =
    mix (some z.domain) s (X z.cut) (noneInserted (restart F z.cut)) (laterSource z.cut q)
      φ ω + N s ω at en
  rw [empty_mix] at en
  rw [density_shift]
  exact en

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem empty_supported (O : Option (ℝ × ℝ)) (t : ℝ≥0) :
    SupportedAt P O (noneInserted F) t :=
  ae_of_all _ fun _ i => Fin.elim0 i

omit [IsProbabilityMeasure P] in
theorem carried_free (q : Emission Ω) : Carries P T none q :=
  ae_of_all _ fun _ => ae_of_all _ fun p h => (h (mem_univ p.2)).elim

end Unified.Theory11.Restart43

import L43.DensityStable

/-! The absolute and shifted free-line tests use the same actual W. -/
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

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem empty_mix (O : Option (ℝ × ℝ)) (t : ℝ≥0) (ξ : Law Ω) (q : Emission Ω) :
    mix O t ξ (noneInserted F) q = densityStart t (stableTest O t) ξ q := by
  funext φ ω
  simp [mix,densityStart,insertStart,impulseRead,add_comm]

theorem white_reads_density (hy : mixed_states W T valid_line45 ν (noneInserted F) q c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) :
    WhiteFree W T c v Y (fun s => densityStart s (heatTest s) ν q) := by
  intro s hs φ hf
  obtain ⟨J,hj,he⟩ := hy.formulas pc hL hc hv hs hf
  have e : onD (spatialDomain none) v = v := by funext s ω y; simp [onD,spatialDomain]
  rw [e] at hj
  refine ⟨J,hj,?_⟩
  change ∀ᵐ ω ∂P, evaluate (Y s) φ ω = mix none s ν (noneInserted F) q φ ω + J s ω at he
  rw [empty_mix] at he
  exact he

theorem density_white_states (hy : mixed_states W T valid_line45 ν (noneInserted F) q c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hq : Density F P T q) (hv : Group16Stop.FieldL2 P F T v) (ht : l+h ≤ T) :
    mixed_states (Shift.white W l) h valid_line45 (Y l) (noneInserted (restart F l))
      (laterSource l q) (later l c) (later l v) (later l Y) := by
  constructor
  · intro t
    change Measurable[restart F l t] (Y (l+t))
    rw [restart,Shift.const]
    exact hy.1 _
  intro t h' φ hf
  have pc' : PredictableField (restart F l) (later l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  have hJ := physical (Shift.white W l) valid_line45 h' pc' hL
    (fun s => hc (l+s)) (field_at_cut45 ht hv) hf
  have e : onD (spatialDomain none) (later l v) = later l v := by
    funext s ω y
    simp [onD,spatialDomain]
  rw [e] at hJ
  obtain ⟨hm,b,hb⟩ := hf
  rw [mixed_read,empty_mix]
  exact white_shift_read (white_reads_density hy pc hL hc hv)
    ((add_le_add_right h' l).trans ht) ⟨hm,b,hb⟩ hJ (read_split ht hq ν h' φ hm b hb)

end Unified.Theory11.Restart43

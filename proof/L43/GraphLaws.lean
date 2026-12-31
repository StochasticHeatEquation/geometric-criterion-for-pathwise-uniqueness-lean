import L43.GraphField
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

variable {C : SegmentLaw Ω} {H : GlobalLaw Ω}
open Classical

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem table_zero (D : MarkedPRM a P F) (c : ScalarField Ω) (B : Inserts F n) :
    ZeroSection P (tableLaw D c B) := by
  intro z η w Z hw
  exact hw.2.2.1.mono fun _ e => e.mono fun _ h => h.2

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem density_zero_section (D : MarkedPRM a P F) (c : ScalarField Ω) (q : Emission Ω) :
    ZeroSection P (densityLaw D c q) := by
  rintro z η w Z ⟨_,hw⟩
  exact hw.2.2.1.mono fun _ e => e.mono fun _ h => h.2

theorem white_table_zero (W : WhiteNoise P F) (c : ScalarField Ω) (B : Inserts F n) :
    ZeroSection P (whiteLaw W c B) := by
  rintro z η w Z ⟨_,_,_,_,rfl⟩
  filter_upwards with ω
  filter_upwards with p hn
  exact ite_eq_right hn

theorem white_density_zero (W : WhiteNoise P F) (c : ScalarField Ω) (q : Emission Ω) :
    ZeroSection P (whiteDensityLaw W c q) := by
  rintro z η w Z ⟨_,_,_,_,rfl⟩
  filter_upwards with ω
  filter_upwards with p hn
  exact ite_eq_right hn

theorem fixed_plan (I : ℝ × ℝ) (T : ℝ≥0) :
    ∃ steps, Plan (univ ×ˢ (openInterval I).V) steps T ∧ ∀ z ∈ steps, z.domain = I := by
  rcases eq_or_ne T 0 with e|h
  · subst T
    exact ⟨[],.start,by simp⟩
  let z : Stage := ⟨0,T,I⟩
  have e : Fits (univ ×ˢ (openInterval I).V) z :=
    ⟨fun _ h => h.2,fun _ _ _ => ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩⟩
  have p : Plan (univ ×ˢ (openInterval I).V) [z] z.last :=
    .next .start (bot_lt_iff_ne_bot.mpr h) e
  exact ⟨[z],by simpa [Stage.last,z] using p,by simp [z]⟩

end Unified.Theory11.Restart43

import Unified.L15Boundary.PostGap

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open Unified Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure Unified.Theory11.White43
open OrderChain OrderChain.StabilityB
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DS5.RealRows
open scoped Unified.Conv
namespace SHEUnified.PairFive.Separate.Absolute.L56
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

theorem actual_states (W : WhiteNoise P F)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ r z y, ‖c r z y‖ ≤ L)
    (hν : Measurable[F 0] ν)
    (h : actual_prefix W T (spatialDomain none) (stableHeat none)
      (onD (spatialDomain none) c) w (white_start full_line ν (noneInserted F))) :
    ∃ Y, states W T full_line ν (noneInserted F) c w Y := by
  have facts := rank_actual W
  have cmp := projected (T := T) W full_line full_line (Subset.refl _) pc hL hc
    facts.read (fun k => Bridge.coordinatePair (Smooth.frame k) P F) facts.heat facts.pastRows
  have sup (t : ℝ≥0) (_ : t ≤ T) : SupportedAt P none (noneInserted F) t :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have hfull : ∀ᵐ z ∂P, ∀ᵐ y ∂(ν z).toMeasure, y ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ mem_univ
  have eq : equation W T full_line ν (noneInserted F) c w :=
    (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hL hc)).mpr h
  obtain ⟨_,Y,_,hy,_⟩ := tables W full_line full_line (Subset.refl _)
    pc hL hc cmp hν hν hfull hfull (ae_of_all _ fun _ => le_rfl) sup sup
    (ae_of_all _ fun _ _ _ _ => le_rfl) eq eq
  exact ⟨Y,hy⟩

end SHEUnified.PairFive.Separate.Absolute.L56
#print axioms SHEUnified.PairFive.Separate.Absolute.L56.actual_states

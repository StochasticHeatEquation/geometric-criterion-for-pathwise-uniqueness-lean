import STV8WhiteProject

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
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

open Unified.Local16 Unified.Local16.ClockRoot
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight (PlaneL ind)
open SHEClosed.Actual.Tight.Series (WhitePath)
variable {γ : ℝ} {μ : State} {reg : Fixed 2} {u v : Paths.Field Ω} {ξ ζ : Ω → State} {l : ℝ≥0}

theorem full_equation
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (v₀ : Strong.Window (.white W) reg γ ζ v)
    (u₀ : Strong.Window (.white W) reg γ ξ u)
    (start : ∀ᵐ z ∂P, ζ z = ξ z + ν z) (T : ℝ≥0) :
    actual_prefix W T (spatialDomain none) (stableHeat none)
      (onD (spatialDomain none) (channel reg γ v u)) (changes v u)
      (white_start full_line ν (noneInserted F)) := by
  obtain ⟨pc,hn,hc⟩ := channel_control reg hg hg' v₀.pred u₀.pred
  have ft := (pair_energy v₀ u₀ pc hc T).1
  apply (physical_iff W (stable_heat_restricts none) (restrict_multiplier none pc hn hc)).mp
  apply (white_equation45 W T ν (channel reg γ v u) (changes v u) ft).mpr
  obtain ⟨A,a,ea⟩ := v₀.mild T
  obtain ⟨B,b,eb⟩ := u₀.mild T
  have ve : ∀ᵐ z ∂P, walsh45 W T (channel reg γ v u) (changes v u) z = A T z - B T z := by
    filter_upwards [ae_all_iff.mpr (fun i => project hg hg' v₀ u₀ a b (Conv.basis i))] with z hz
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,hz i]
  filter_upwards [ve,ea,eb,start] with z hz ha hb h0
  have hi : Conv.init T (ζ z) = Conv.init T (ξ z) + Conv.init T (ν z) := by
    rw [h0,Conv.init,FiniteMeasure.toMeasure_add,integral_add_measure
      (Conv.atom_integrable T 0 (ξ z)) (Conv.atom_integrable T 0 (ν z))]
    rfl
  have he : linked45 W T ν (channel reg γ v u) (changes v u) z =
      (Conv.init T (ζ z) + A T z) - (Conv.init T (ξ z) + B T z) := by
    rw [linked45,hz,hi]
    abel
  rw [he]
  refine ((Conv.field_ae ha.2.1).sub (Conv.field_ae hb.2.1)).trans ?_
  rw [Conv.spaceTime_eq]
  exact ae_restrict_of_ae (Lp.coeFn_sub _ _).symm

end SHEUnified.PairFive.Separate.Absolute.L56

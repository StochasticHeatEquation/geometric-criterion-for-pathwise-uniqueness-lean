import DotEveryLimit

/-! Retain the whole block, including the full array and every
terminal measure, and append the measured masses simultaneously. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (path path_meas field_known display)
open SHEClosed.Actual.PathSpace.Group08
open SHEClosed.Actual.Limit (start represent_box)
open SHEClosed.Actual.Tight hiding State
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

attribute [local instance] ambient_polish
local instance ambientMeasMass (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambientBorelMass (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
variable {m d : ℕ} {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ωn n → Observed slabs m} {L : Ω → Observed slabs m}
    {Y : ∀ n, Fin m → Paths.Process (Ωn n)} {Z : Fin m → Paths.Process Ω}

def withMass (x : Block m d) : Block m d × (Fin d → ℝ≥0) :=
  (x, fun i => (x.2 i).mass)

theorem withMass_cont (m d : ℕ) : Continuous (withMass (m:=m) (d:=d)) :=
  continuous_id.prodMk (continuous_pi fun i =>
    FiniteMeasure.continuous_mass.comp ((continuous_apply i).comp continuous_snd))

theorem AllSlices.with_mass (h : AllSlices Pn P X L Y Z)
    (j : Fin d → Fin m) (t : Fin d → ℝ≥0) (ht : ∀ k, 0 < t k) :
    TendstoInDistribution
      (fun n ω => ((ambient (X n ω),fun k => Y n (j k) (t k) ω),
        fun k => (Y n (j k) (t k) ω).mass)) atTop
      (fun ω => ((ambient (L ω),fun k => Z (j k) (t k) ω),
        fun k => (Z (j k) (t k) ω).mass)) Pn P :=
  (h d j t ht).continuous_comp (withMass_cont m d)

end DotIntegrals.Regularization
end

import DS5GateScalar09
import Unified.ClockCutoff
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Couple.Lip
open DS5.Box (area fld)
open DS5.Gauss (rect)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal
namespace DS5.Gate09
set_option maxHeartbeats 1900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {γ ξ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}

open Unified.Local16.Strong (Reader Laws RepresentsFamily)
open DS5.Accepted DS5.Freeze
open G23.JointLaw (WhiteData WhiteLaw)
open Unified.Local16.Strong (Fixed)
open Unified.Local16 Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

def LinearMild [G.IsComplete P] [G.IsRightContinuous] (W : WhiteNoise P G)
    (a : Fixed 2) (γ : ℝ) (u v : Paths.Field Ω) : Prop :=
  Group16Stop.Mild P G 1 (spatialDomain none) (stableHeat none)
    (fun _ => 0) (asSource 1 (forcing a.ξ γ v) (zeroAtoms G)) 0 (diff u v)
      (Group16Stop.white W (stableHeat none) 1 (coeff a γ u v) (diff u v))

theorem actual_scalar [G.IsComplete P] [G.IsRightContinuous]
    (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ) (hl : γ < 1)
    {ρ : Measure WhiteData} {K' : Laws WhiteData} [IsMarkovKernel K']
    {f : Reader WhiteData}
    (rep : RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K' f)
    {g : Ω → FiniteMeasure ℝ} (mg : Measurable[G 0] g) :
    ScalarData P G 1 none (forcing ξ γ (rule (read f) g (encode ∘ DS5.Mass.shiftedCode W))) := by
  have hB : 0 < volume.real rect.carrier := by rw [DS5.Gauss.rect_mass]; norm_num
  have ht := DotCM.Mix.gaussian_translated_source_family W hp ⟨hγ,hl⟩ rep mg rect hB
  obtain ⟨pred,sq,_⟩ := ht.2.2 (Clock.test 1) (Clock.test_smooth 1)
  let X := DotCM.translated W g (DotCM.Mix.solution f) rect
  change ScalarData P G 1 none (forcing ξ γ (leftDensity X))
  rw [forcing_eq X hp (by linarith) hl.le]
  exact plane_data _ pred sq

#print axioms actual_scalar
end DS5.Gate09

import DS5GateResponse09
import DS5GateOrder09
import DS5GateWhite09
import DS5GateMarked09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open G23.JointLaw (WhiteLaw MarkedLaw whiteRecord MarkedData)
open Group17.StableArray (fullArray)
open DotCM.Mix (restore supportedBox outputBound)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 4700000
universe u
variable {L γ q b C : ℝ}


variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    {ξ : ℝ}

theorem top_pred (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ) (hl : γ < 1)
    {ρ : Measure G23.JointLaw.WhiteData} {K' : Laws G23.JointLaw.WhiteData} [IsMarkovKernel K']
    {f : Reader G23.JointLaw.WhiteData}
    (rep : RepresentsFamily (WhiteLaw.{0} (white_reg ξ hp) γ) ρ K' f)
    {g : Ω → State} (mg : Measurable[G 0] g) :
    Paths.PredictableField G.predictable (rule (read f) g (encode ∘ DS5.Mass.shiftedCode W)) := by
  have hB : 0 < volume.real DS5.Gauss.rect.carrier := by rw [rect_mass]; norm_num
  have ht := DotCM.Mix.gaussian_translated_source_family W hp ⟨hγ,hl⟩ rep mg DS5.Gauss.rect hB
  exact ht.2.1.predictable

theorem domain (i : Stable.Index) (reg : Fixed i.val) {h : ℝ} (hp : 0 < h) (x : ℝ) :
    let E := (fun y => x + Real.sqrt h * y) ⁻¹' reg.A
    OrdConnected E ∧ Bornology.IsBounded E := by
  intro E
  have hr := Real.sqrt_pos.mpr hp
  have mo : Monotone (fun y => x + Real.sqrt h * y) := fun _ _ hy =>
    add_le_add_right (mul_le_mul_of_nonneg_left hy hr.le) _
  refine ⟨reg.interval.preimage_mono mo,?_⟩
  obtain ⟨l,lm⟩ := (reg.bounded i.property.2).bddBelow
  obtain ⟨u,um⟩ := (reg.bounded i.property.2).bddAbove
  apply (isCompact_Icc (a:=(l-x)/Real.sqrt h) (b:=(u-x)/Real.sqrt h)).isBounded.subset
  intro y hy
  have lo : l ≤ x + Real.sqrt h*y := lm hy
  have hi : x + Real.sqrt h*y ≤ u := um hy
  exact ⟨(div_le_iff₀' hr).mpr (by linarith),(le_div_iff₀' hr).mpr (by linarith)⟩

#print axioms top_pred
#print axioms domain
end DS5.Gate09

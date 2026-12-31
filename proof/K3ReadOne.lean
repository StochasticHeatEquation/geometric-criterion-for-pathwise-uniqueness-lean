import Mathlib.MeasureTheory.Measure.SeparableMeasure
import K3PastCommon
import K3WhiteTail
import K3StableTail
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Theory12.HAP CriticalGeometry
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.K3.Fixed
local instance : MeasurableSpace One := borel _
local instance : BorelSpace One := ⟨rfl⟩
variable {Ω : Type*} [m : MeasurableSpace Ω]

open Classical in
def read (g : ℝ → ℝ) : One := if h : Integrable g then h.toL1 g else 0

theorem read_ae {g : ℝ → ℝ} (h : Integrable g) : (read g : ℝ → ℝ) =ᵐ[volume] g := by
  rw [read,dif_pos h]
  exact h.coeFn_toL1

theorem read_meas {g : Ω → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun w => read (g w)) := by
  classical
  letI : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let L := fun w => read (g w)
  have mi : MeasurableSet {w | Integrable (g w)} := by
    have eq : {w | Integrable (g w)} = {w | (∫⁻ y, ‖g w y‖ₑ) < ∞} := by
      ext w
      have ms : Measurable (g w) := hg.comp (measurable_const.prodMk measurable_id)
      exact ⟨fun h => h.hasFiniteIntegral,fun h => ⟨ms.aestronglyMeasurable,h⟩⟩
    rw [eq]
    exact measurableSet_lt (hg.enorm.lintegral_prod_right' (ν:=volume)) measurable_const
  have hm (y : One) : Measurable (fun x => dist (L x) y) := by
    have hj : Measurable (fun p : Ω × ℝ => |g p.1 p.2 - y p.2|) :=
      continuous_abs.measurable.comp (hg.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_snd))
    have h := (hj.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
    have mm : Measurable (fun w => if Integrable (g w) volume then
        ∫ x, |g w x - y x| else dist (0:One) y) := Measurable.ite mi h measurable_const
    convert mm using 1
    funext w
    by_cases hw : Integrable (g w)
    · rw [if_pos hw,one_dist]
      apply integral_congr_ae
      filter_upwards [read_ae hw] with x hx
      simp only [L,hx]
    simp [hw,L,read,Set.piecewise]
  apply measurable_of_isOpen
  intro S hS
  choose rad hrad hsub using fun y : S => Metric.isOpen_iff.mp hS y.val y.property
  let B := fun y : S => Metric.ball y.val (rad y)
  have hu : (⋃ y, B y) = S := by
    refine subset_antisymm (iUnion_subset hsub) fun y hy => ?_
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hrad _)⟩
  obtain ⟨C,hC,hc⟩ := isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
  change MeasurableSet (L ⁻¹' S)
  rw [← hu,← hc,preimage_iUnion₂]
  exact MeasurableSet.biUnion hC (fun y _ => measurableSet_lt (hm y.val) measurable_const)


#print axioms read_meas
end SHEUnified.K3.Fixed
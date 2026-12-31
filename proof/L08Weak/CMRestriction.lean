import CMFiniteCharge
import Unified.Theory15.MildAfterCutSpace

/-! Restriction from the actual full convolution space to the signed mild strip. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}

def cutOp : Conv.Space →L[ℝ] E 0 1 where
  toFun := project 0 1
  map_add' x y := by
    apply Lp.ext
    exact ((project_ae 0 1 _).trans (ae_restrict_of_ae (Lp.coeFn_add x y))).trans
      (((project_ae 0 1 x).add (project_ae 0 1 y)).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c x := project_smul 0 1 c x
  cont := project_cont 0 1

omit m in
theorem cut_heat (H : ℝ≥0 → Ω → ℝ → ℝ) (v : ℝ≥0) (ω : Ω) (y : ℝ) :
    cutOp (Pair.heat 1 H v ω y) = H v ω y • atom 0 1 v y :=
  project_smul _ _ _ _

theorem cut_charge (S : Kernel Ω Source.Z) (ω : Ω) [IsFiniteMeasure (S ω)] :
    cutOp (Source.Moment.input S 1 ω) = ∫ z, atom 0 1 z.1 z.2 ∂S ω := by
  exact (cutOp.integral_comp_comm (Source.Moment.input_integrable 1 (S ω))).symm

theorem cut_strip : Local17.Short.strip 0 1 = slab 0 1 := by
  rw [Local17.Short.strip,slab_eq,restrict_Ioo_eq_restrict_Ioc]
  rfl

theorem cut_mild {S : Kernel Ω Source.Z} {ω : Ω} [IsFiniteMeasure (S ω)]
    {u : Paths.Field Ω} {M : Conv.Space}
    {h : MemLp (fun z : ℝ × ℝ => (u z.1.toNNReal ω z.2 : ℝ)) 2 (slab 0 1)}
    (he : h.toLp _ = cutOp M + ∫ z, atom 0 1 z.1 z.2 ∂S ω) :
    ∀ᵐ z ∂Local17.Short.strip 0 1,
      (u z.1.toNNReal ω z.2 : ℝ) = (M + Source.Moment.input S 1 ω : Conv.Space) z := by
  rw [cut_strip]
  rw [← cut_charge,← map_add] at he
  have hi := h.coeFn_toLp
  rw [he] at hi
  exact hi.symm.trans (project_ae 0 1 _)

end DotCM.Mix
#check @DotCM.Mix.cut_heat
#print axioms DotCM.Mix.cut_heat
#check @DotCM.Mix.cut_charge
#print axioms DotCM.Mix.cut_charge
#check @DotCM.Mix.cut_strip
#print axioms DotCM.Mix.cut_strip
#check @DotCM.Mix.cut_mild
#print axioms DotCM.Mix.cut_mild

import Group12Main.Compare
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


theorem var_parts (μ ν : FM) :
    (variation μ ν).toMeasure =
      (μ.toMeasure - ν.toMeasure) + (ν.toMeasure - μ.toMeasure) := by
  change (μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure).totalVariation = _
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]

lemma var_le (μ ν : FM) : (variation μ ν).toMeasure ≤ μ.toMeasure + ν.toMeasure := by
  rw [var_parts]
  exact add_le_add Measure.sub_le Measure.sub_le

lemma focus_var (b k : ℝ) (μ ν : FM) :
    let D := (focus b k 0 (variation μ ν)).toMeasure
    (variation (focus b k 0 μ) (focus b k 0 ν)).toMeasure ≤ D+D := by
  have cmp (x y : FM) :
      (focus b k 0 x).toMeasure - (focus b k 0 y).toMeasure ≤
        (focus b k 0 (variation x y)).toMeasure := by
    apply Measure.sub_le_of_le_add
    let g := fun z : ℝ => (z-0)/Real.sqrt b
    have mg : Measurable g := by unfold g; fun_prop
    have h := Measure.map_mono (le_variation_add x y) mg
    rw [Measure.map_add _ _ mg] at h
    intro E
    have e := mul_le_mul_right (h E) (ENNReal.ofReal (b^(-k-1/2)))
    rw [Measure.add_apply,mul_add] at e
    exact e
  have c := cmp ν μ
  rw [variation_symm ν μ] at c
  dsimp only
  rw [var_parts]
  exact add_le_add (cmp μ ν) c

def localTV (R : ℝ) (μ ν : FM) :=
  (variation μ ν).toMeasure.real (Icc (-R) R)

lemma focus_local (hb : 0 < b) (k R : ℝ) (μ ν : FM) :
    localTV R (focus b k 0 μ) (focus b k 0 ν) ≤
      2 * (b^(-k-1/2) * localTV (Real.sqrt b * R) μ ν) := by
  let E := Icc (-R) R
  let D := (focus b k 0 (variation μ ν)).toMeasure
  have hp := Real.sqrt_pos.mpr hb
  have pre : (fun z : ℝ => (z-0)/Real.sqrt b) ⁻¹' Icc (-R) R =
      Icc (-(Real.sqrt b * R)) (Real.sqrt b * R) := by
    ext y
    simp only [mem_preimage,mem_Icc,sub_zero,le_div_iff₀ hp,div_le_iff₀ hp,neg_mul,mul_comm R]
  have e : D.real E = b^(-k-1/2) * localTV (Real.sqrt b * R) μ ν := by
    change (ENNReal.ofReal (b^(-k-1/2)) *
      (variation μ ν).toMeasure.map (fun z : ℝ => (z-0)/Real.sqrt b) (Icc (-R) R)).toReal = _
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc,pre,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have le : localTV R (focus b k 0 μ) (focus b k 0 ν) ≤ (D+D).real E :=
    ENNReal.toReal_mono (measure_ne_top _ _) (focus_var b k μ ν E)
  rw [measureReal_add_apply,e,← two_mul] at le
  exact le

theorem local_tail {δ : ℝ} (pd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ μ ν : FM, gap μ ν ≤ heatKernel 128 0 * localTV R μ ν +
      δ * (Unified.Local17.Physical.moment μ 256 + Unified.Local17.Physical.moment ν 256) := by
  obtain ⟨R,hR,out⟩ := heat_outside pd
  refine ⟨R,hR,?_⟩
  intro μ ν
  let D := variation μ ν
  let E := Icc (-R) R
  let g := E.indicator (fun _ => heatKernel 128 0)
  have gi : Integrable g D.toMeasure := (integrable_const _).indicator measurableSet_Icc
  have hi := moment_int D (by norm_num : (0:ℝ)<256)
  have bound : gap μ ν ≤ ∫ x, g x + δ * heatKernel 256 x ∂D.toMeasure := by
    refine integral_mono (moment_int D (by norm_num : (0:ℝ) < 128)) (gi.add (hi.const_mul δ)) ?_
    intro x
    change heatKernel 128 x ≤ g x + δ*heatKernel 256 x
    unfold g
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact (heatKernel_le_at_zero (by norm_num : (0:ℝ)<128) x).trans
        (le_add_of_nonneg_right (mul_nonneg pd.le (heatKernel_nonneg _ _)))
    rw [indicator_of_notMem hx,zero_add]
    exact out x hx
  have eq : (∫ x, g x ∂D.toMeasure) = heatKernel 128 0 * localTV R μ ν := by
    unfold g
    rw [integral_indicator (show MeasurableSet E from measurableSet_Icc),
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  rw [integral_add gi (hi.const_mul _),eq,integral_const_mul] at bound
  refine bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pd.le))
  have i := moment_int μ (by norm_num : (0:ℝ) < 256)
  have j := moment_int ν (by norm_num : (0:ℝ) < 256)
  unfold Unified.Local17.Physical.moment
  rw [← integral_add_measure i j]
  exact integral_mono_measure (var_le _ _) (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.add_measure j)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.var_parts
#print axioms SHEUnified.Group12.Slice.var_parts
#check SHEUnified.Group12.Slice.var_le
#print axioms SHEUnified.Group12.Slice.var_le
#check SHEUnified.Group12.Slice.focus_var
#print axioms SHEUnified.Group12.Slice.focus_var
#check SHEUnified.Group12.Slice.localTV
#print axioms SHEUnified.Group12.Slice.localTV
#check SHEUnified.Group12.Slice.focus_local
#print axioms SHEUnified.Group12.Slice.focus_local
#check SHEUnified.Group12.Slice.local_tail
#print axioms SHEUnified.Group12.Slice.local_tail

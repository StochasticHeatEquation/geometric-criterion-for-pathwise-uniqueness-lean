import Unified.RenewPRMBase

/-! Extend the predictable set identity to nonnegative fields, with no
boundedness, integrability or independent-increment conclusion. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)

def rearrange (z : Ω × Point) := ((z.2.1,z.1),z.2.2)

private theorem rearrange_meas :
    @Measurable (Ω × Point) ((ℝ≥0 × Ω) × ℝ × ℝ) _
      (F.predictable.prod inferInstance) rearrange := by
  intro S hS
  exact Shift.predSet.meas (F := F) (E := rearrange ⁻¹' S) hS

theorem campbell {f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞}
    (hf : Measurable[F.predictable.prod inferInstance] f) :
    AEMeasurable (fun ω => ∫⁻ p, f (rearrange (ω,p)) ∂D.N ω) P ∧
    (∫⁻ ω, ∫⁻ p, f (rearrange (ω,p)) ∂D.N ω ∂P) =
      ∫⁻ z, f (rearrange z) ∂P.prod (intensity a) := by
  refine @Measurable.ennreal_induction ((ℝ≥0 × Ω) × ℝ × ℝ)
    (F.predictable.prod inferInstance)
    (fun g => AEMeasurable (fun ω => ∫⁻ p, g (rearrange (ω,p)) ∂D.N ω) P ∧
      (∫⁻ ω, ∫⁻ p, g (rearrange (ω,p)) ∂D.N ω ∂P) =
        ∫⁻ z, g (rearrange z) ∂P.prod (intensity a)) ?_ ?_ ?_ f hf
  · intro c S hS
    let E := (rearrange (Ω := Ω)) ⁻¹' S
    have hp : Shift.predSet F E := hS
    have he : (fun z : Ω × Point => S.indicator (fun _ => c) (rearrange z)) =
        E.indicator (fun _ => c) := by
      ext z
      rfl
    have hsec (ω) : (∫⁻ p, S.indicator (fun _ => c) (rearrange (ω,p)) ∂D.N ω) =
        c * D.N ω (Prod.mk ω ⁻¹' E) := by
      rw [← setLIntegral_const,← lintegral_indicator (measurable_prodMk_left hp.meas)]
      exact lintegral_congr fun _ => rfl
    simp_rw [hsec]
    obtain ⟨hm,hc⟩ := Shift.count_lift D hp
    refine ⟨aemeasurable_const.mul hm,?_⟩
    rw [lintegral_const_mul'' _ hm,hc,he,lintegral_indicator hp.meas,setLIntegral_const]
  · intro f g _ hf _ ih ik
    have hm := hf.comp (rearrange_meas (F := F))
    have he (ω) := lintegral_add_left (μ := D.N ω)
      (hm.comp (measurable_prodMk_left (x := ω))) (fun p => g (rearrange (ω,p)))
    simp only [Pi.add_apply,Function.comp_apply] at he ⊢
    simp_rw [he]
    refine ⟨ih.1.add ik.1,?_⟩
    rw [lintegral_add_left' ih.1,ih.2,ik.2]
    exact (lintegral_add_left hm (fun z => g (rearrange z))).symm
  · intro f hf hmono ih
    have hm (n) := (hf n).comp (rearrange_meas (F := F))
    have he (ω) : (∫⁻ p, ⨆ n, f n (rearrange (ω,p)) ∂D.N ω) =
        ⨆ n, ∫⁻ p, f n (rearrange (ω,p)) ∂D.N ω :=
      lintegral_iSup (fun n => (hm n).comp measurable_prodMk_left)
        (fun _ _ h _ => hmono h _)
    simp_rw [he]
    refine ⟨AEMeasurable.iSup fun n => (ih n).1,?_⟩
    rw [lintegral_iSup' (fun n => (ih n).1) (ae_of_all _ fun _ _ _ h =>
      lintegral_mono fun _ => hmono h _)]
    exact (iSup_congr fun n => (ih n).2).trans
      (lintegral_iSup hm (fun _ _ h _ => hmono h _)).symm

end Unified.Local16

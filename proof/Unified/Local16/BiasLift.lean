import Unified.Local16.CrossCount
import Unified.Local16.Campbell

/-! Campbell identity under an absolutely continuous law, for arbitrary
nonnegative predictable fields. The multiplier may be random and unbounded. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)
  {b : Ω × Point → ℝ}

theorem pred_rearrange :
    @Measurable (Ω × Point) ((ℝ≥0 × Ω) × ℝ × ℝ) _
      (F.predictable.prod inferInstance) rearrange := by
  intro S hS
  exact Shift.predSet.meas (F := F) (E := rearrange ⁻¹' S) hS

theorem bias_lift (hac : Q ≪ P) (hb : MarkedPredictable F b) (T : ℝ≥0)
    (h : ∀ k : Ω × Point → ℝ, MarkedPredictable F k → (∀ z, k z = 0 ∨ k z = 1) →
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (b (ω,p) * k (ω,p)) ∂intensity a ∂Q)
    {f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞}
    (hf : Measurable[F.predictable.prod inferInstance] f) :
    AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
    (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
      ∫⁻ z, ENNReal.ofReal (b z) * f (rearrange z) ∂Q.prod ((intensity a).restrict (before T)) := by
  let M := Q.prod ((intensity a).restrict (before T))
  let B := fun z => ENNReal.ofReal (b z)
  have hm : Measurable B := hb.measurable.ennreal_ofReal
  refine @Measurable.ennreal_induction ((ℝ≥0 × Ω) × ℝ × ℝ)
    (F.predictable.prod inferInstance)
    (fun g => AEMeasurable (fun ω => ∫⁻ p in before T, g (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, g (rearrange (ω,p)) ∂D.N ω ∂Q) =
      ∫⁻ z, B z * g (rearrange z) ∂M) ?_ ?_ ?_ f hf
  · intro c S hS
    let E := (rearrange (Ω := Ω)) ⁻¹' S
    have hp : Shift.predSet F E := hS
    let k := E.indicator (fun _ => (1 : ℝ))
    have hk : MarkedPredictable F k := hp.ind
    have hz (z) : k z = 0 ∨ k z = 1 := by by_cases h : z ∈ E <;> simp [k,h]
    have he (z : Ω × Point) :
        S.indicator (fun _ => c) (rearrange z) = c * ENNReal.ofReal (k z) := by
      by_cases hw : rearrange z ∈ S <;> simp [k,E,hw]
    have hw (z : Ω × Point) : B z * (c * ENNReal.ofReal (k z)) =
        c * ENNReal.ofReal (b z * k z) := by
      rcases hz z with hx|hx <;> simp [hx,B,mul_comm]
    have hi (ω) : (∫⁻ p in before T, c * ENNReal.ofReal (k (ω,p)) ∂D.N ω) =
        c * picked D T k ω := by
      have hu : Measurable (fun p => ENNReal.ofReal (k (ω,p))) :=
        (hk.measurable.comp (measurable_prodMk_left (x := ω))).ennreal_ofReal
      rw [lintegral_const_mul _ hu,picked_eq D hk hz]
    simp_rw [he,hw,hi]
    have hu := picked_meas D hk hac T
    refine ⟨aemeasurable_const.mul hu,?_⟩
    have hv : Measurable (fun z => ENNReal.ofReal (b z * k z)) :=
      (hb.measurable.mul hk.measurable).ennreal_ofReal
    rw [lintegral_const_mul'' _ hu,lintegral_const_mul _ hv,lintegral_prod _ hv.aemeasurable]
    have hh := h k hk hz
    simp_rw [picked_eq D hk hz] at hh
    exact congrArg (c * ·) hh
  · intro f g _ hf _ ih ik
    have hu := hf.comp (pred_rearrange (F := F))
    have he (ω) := lintegral_add_left (μ := (D.N ω).restrict (before T))
      (hu.comp (measurable_prodMk_left (x := ω))) (fun p => g (rearrange (ω,p)))
    simp only [Pi.add_apply,Function.comp_apply] at he ⊢
    simp_rw [he,mul_add]
    refine ⟨ih.1.add ik.1,?_⟩
    rw [lintegral_add_left' ih.1,ih.2,ik.2]
    exact (lintegral_add_left (hm.mul hu) (fun z => B z * g (rearrange z))).symm
  · intro f hf hmono ih
    have hu (n) := (hf n).comp (pred_rearrange (F := F))
    have he (ω) : (∫⁻ p in before T, ⨆ n, f n (rearrange (ω,p)) ∂D.N ω) =
        ⨆ n, ∫⁻ p in before T, f n (rearrange (ω,p)) ∂D.N ω :=
      lintegral_iSup (fun n => (hu n).comp measurable_prodMk_left) (fun _ _ h _ => hmono h _)
    simp_rw [he,ENNReal.mul_iSup]
    refine ⟨AEMeasurable.iSup fun n => (ih n).1,?_⟩
    rw [lintegral_iSup' (fun n => (ih n).1) (ae_of_all _ fun _ _ _ h =>
      lintegral_mono fun _ => hmono h _)]
    exact (iSup_congr fun n => (ih n).2).trans
      (lintegral_iSup (fun n => hm.mul (hu n))
        (fun _ _ h _ => mul_le_mul_right (hmono h _) _)).symm

end Unified.Local16

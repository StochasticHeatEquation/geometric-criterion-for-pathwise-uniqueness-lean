import Unified.Theory14.UsualGraph
import Unified.Theory14.SourceAccepted

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    [Q.IsComplete] {D : Finset ℤ} {Y : Ω → Space D} {L : Model D} {T : ℝ≥0}
    (hy : MeasurePreserving Y Q (law D (fullIntensity L T)))

abbrev Test (Ω : Type*) := (ℝ≥0 × Ω) × ℝ × ℝ → ℝ≥0∞

omit [IsProbabilityMeasure Q] in
/-- The product order in Theory13.Compensation, including all threshold marks. -/
theorem nested (ν : Measure ℝ) [SigmaFinite ν] (g : Test Ω)
    (hg : Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] g) (ω : Ω) :
    (∫⁻ p, g ((p.1,ω),p.2) ∂(dt T).prod ((K L).prod ν)) =
    ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂ν ∂K L ∂dt T := by
  have hm : Measurable (fun p : Point => g ((p.1,ω),p.2)) :=
    ((hg.comp (swap_pred (usual Q (recorded hy.measurable)) (fullIntensity L T))).mono
      (field_le _ _) le_rfl).comp measurable_prodMk_left
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun s => lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable

theorem full_compensation (i : ℤ) (hi : i ∈ D) (g : Test Ω)
    (hg : Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] g) :
    Measurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂driver Y i ω) ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂driver Y i ω ∂Q) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K L ∂dt T ∂Q := by
  have hm := hg.comp (swap_pred (usual Q (recorded hy.measurable)) (fullIntensity L T))
  refine ⟨raw_meas hy.measurable ⟨i,hi⟩ (hm.mono (field_le _ _) le_rfl),?_⟩
  exact (graph_integral hy ⟨i,hi⟩ (full_zero L T) hm).trans
    (lintegral_congr (nested hy volume g hg))

/-- Literal proposition supplied to Theory13.HasCompensator. -/
theorem has_compensator (i : ℤ) (hi : i ∈ D) :
    ∀ g : Test Ω, Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] g →
    AEMeasurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂driver Y i ω) Q ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂driver Y i ω ∂Q) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K L ∂dt T ∂Q :=
  fun g hg => ⟨(full_compensation hy i hi g hg).1.aemeasurable,
    (full_compensation hy i hi g hg).2⟩

theorem positive_compensation (i : ℤ) (hi : i ∈ D) (g : Test Ω)
    (hg : Measurable[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] g) :
    Measurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂(driver Y i ω).restrict positiveAxis) ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂(driver Y i ω).restrict positiveAxis ∂Q) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a in Ioi (0 : ℝ), g ((s,ω),z,a)
        ∂volume ∂K L ∂dt T ∂Q := by
  let A : Set ((ℝ≥0 × Ω) × ℝ × ℝ) := {x | 0 < x.2.2}
  have ma : MeasurableSet[(usual Q (recorded hy.measurable)).predictable.prod inferInstance] A := by
    let : MeasurableSpace (ℝ≥0 × Ω) := (usual Q (recorded hy.measurable)).predictable
    exact (show Measurable (fun x : (ℝ≥0 × Ω) × ℝ × ℝ => x.2.2) from
      measurable_snd.snd) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)
  have he (ω : Ω) (μ : Measure Raw) :
      (∫⁻ p, A.indicator g ((p.1,ω),p.2) ∂μ) =
        ∫⁻ p, g ((p.1,ω),p.2) ∂μ.restrict positiveAxis := by
    rw [← lintegral_indicator axis_meas]
    apply lintegral_congr
    intro p
    by_cases hp : 0 < p.2.2 <;> simp [A,positiveAxis,hp]
  have hm := (hg.indicator ma).comp (swap_pred (usual Q (recorded hy.measurable)) (fullIntensity L T))
  have h := graph_integral hy ⟨i,hi⟩ (full_zero L T) hm
  have hr := raw_meas hy.measurable ⟨i,hi⟩ (hm.mono (field_le _ _) le_rfl)
  simp only [Function.comp_def,he,restrict_intensity] at h hr
  exact ⟨hr,h.trans (lintegral_congr (nested hy (volume.restrict (Ioi 0)) g hg))⟩

end Unified.Theory14.Source.Lift

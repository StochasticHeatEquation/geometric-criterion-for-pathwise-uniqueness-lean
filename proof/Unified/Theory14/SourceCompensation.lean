import Unified.Theory14.SourceGraph
import Unified.Theory14.SourceAccepted

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {D : Finset ℤ} (L : Model D) (T : ℝ≥0)

abbrev Test (D : Finset ℤ) := (ℝ≥0 × Space D) × ℝ × ℝ → ℝ≥0∞

/-- The product order in Theory13.Compensation, including all threshold marks. -/
theorem nested (ν : Measure ℝ) [SigmaFinite ν] (g : Test D)
    (hg : Measurable[(history D).predictable.prod inferInstance] g) (ω : Space D) :
    (∫⁻ p, g ((p.1,ω),p.2) ∂(dt T).prod ((K L).prod ν)) =
    ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂ν ∂K L ∂dt T := by
  have hm : Measurable (fun p : Point => g ((p.1,ω),p.2)) :=
    (hg.comp (Events.swap_meas (F := history D))).comp measurable_prodMk_left
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun s => lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable

theorem full_compensation (i : ℤ) (hi : i ∈ D) (g : Test D)
    (hg : Measurable[(history D).predictable.prod inferInstance] g) :
    Measurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂noise D i ω) ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂noise D i ω ∂law D (fullIntensity L T)) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K L ∂dt T ∂law D (fullIntensity L T) := by
  have hm := hg.comp (swap_pred D (fullIntensity L T))
  refine ⟨raw_meas ⟨i,hi⟩ (hm.mono (field_le _ _) le_rfl),?_⟩
  exact (graph_integral ⟨i,hi⟩ (full_zero L T) hm).trans
    (lintegral_congr (nested L T volume g hg))

/-- Literal proposition supplied to Theory13.HasCompensator. -/
theorem has_compensator (i : ℤ) (hi : i ∈ D) :
    ∀ g : Test D, Measurable[(history D).predictable.prod inferInstance] g →
    AEMeasurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂noise D i ω) (law D (fullIntensity L T)) ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂noise D i ω ∂law D (fullIntensity L T)) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K L ∂dt T ∂law D (fullIntensity L T) :=
  fun g hg => ⟨(full_compensation L T i hi g hg).1.aemeasurable,
    (full_compensation L T i hi g hg).2⟩

theorem positive_compensation (i : ℤ) (hi : i ∈ D) (g : Test D)
    (hg : Measurable[(history D).predictable.prod inferInstance] g) :
    Measurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂positive (noise D) i ω) ∧
    (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂positive (noise D) i ω ∂law D (fullIntensity L T)) =
      ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a in Ioi (0 : ℝ), g ((s,ω),z,a)
        ∂volume ∂K L ∂dt T ∂law D (fullIntensity L T) := by
  let A : Set ((ℝ≥0 × Space D) × ℝ × ℝ) := {x | 0 < x.2.2}
  have ma : MeasurableSet[(history D).predictable.prod inferInstance] A := by
    let : MeasurableSpace (ℝ≥0 × Space D) := (history D).predictable
    exact (show Measurable (fun x : (ℝ≥0 × Space D) × ℝ × ℝ => x.2.2) from
      measurable_snd.snd) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)
  have he (ω : Space D) (μ : Measure Raw) :
      (∫⁻ p, A.indicator g ((p.1,ω),p.2) ∂μ) =
        ∫⁻ p, g ((p.1,ω),p.2) ∂μ.restrict positiveAxis := by
    rw [← lintegral_indicator axis_meas]
    apply lintegral_congr
    intro p
    by_cases hp : 0 < p.2.2 <;> simp [A,positiveAxis,hp]
  have hm := (hg.indicator ma).comp (swap_pred D (fullIntensity L T))
  have h := graph_integral ⟨i,hi⟩ (full_zero L T) hm
  have hr := raw_meas (D := D) ⟨i,hi⟩ (hm.mono (field_le _ _) le_rfl)
  simp only [Function.comp_def,he,restrict_intensity] at h hr
  exact ⟨hr,h.trans (lintegral_congr (nested L T (volume.restrict (Ioi 0)) g hg))⟩

end Unified.Theory14.Source

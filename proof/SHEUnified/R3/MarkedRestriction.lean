import SHEUnified.R3.PositiveMean
import SheTheorem.PredictableRead

open MeasureTheory Set Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {N : ℤ → Ω → Measure Dual.Raw}
    {D : Finset ℤ} {δ : Measure Dual.Raw} {L : Dual.Model D} {T : ℝ≥0}

/-- A compensation identity before any time or threshold restriction. -/
def MarkedCompensation (D : Finset ℤ) (δ : Measure Dual.Raw) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (N : ℤ → Ω → Measure Dual.Raw) : Prop :=
  ∀ i ∈ D, ∀ g : Unified.Theory13.Test Ω, Measurable[F.predictable.prod inferInstance] g →
    AEMeasurable (raw (N i) g) P ∧
    (∫⁻ ω, raw (N i) g ω ∂P) = ∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂δ ∂P

/-- Restricting a single driving measure and its intensity to the same
deterministic time-mark region preserves the original filtration. -/
theorem restrict_marked (h : MarkedCompensation D δ P F N)
    {B : Set Dual.Raw} (hb : MeasurableSet B) :
    MarkedCompensation D (δ.restrict B) P F (fun i ω => (N i ω).restrict B) := by
  intro i hi g hg
  let A := (fun x : (ℝ≥0 × Ω) × ℝ × ℝ => (x.1.1,x.2)) ⁻¹' B
  have ha : MeasurableSet[F.predictable.prod inferInstance] A := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst).prodMk
      measurable_snd) hb
  have he (ω : Ω) (μ : Measure Dual.Raw) :
      (∫⁻ p, A.indicator g ((p.1,ω),p.2) ∂μ) =
        ∫⁻ p, g ((p.1,ω),p.2) ∂μ.restrict B := by
    rw [← lintegral_indicator hb]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ B <;> simp [A,hp]
  obtain ⟨hm,hc⟩ := h i hi _ (hg.indicator ha)
  unfold raw at hm hc
  simp_rw [he] at hm hc
  exact ⟨hm,hc⟩

theorem marked_full (h : MarkedCompensation D (Dual.fullIntensity L T) P F N) :
    ∀ i ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (N i) := by
  intro i hi g hg
  obtain ⟨hm,hc⟩ := h i hi g hg
  refine ⟨hm,hc.trans (lintegral_congr fun ω => ?_)⟩
  have hv : Measurable (fun p : Dual.Raw => g ((p.1,ω),p.2)) :=
    (hg.comp (Events.swap_meas (F := F))).comp measurable_prodMk_left
  unfold Dual.fullIntensity
  rw [lintegral_prod _ hv.aemeasurable]
  exact lintegral_congr fun s => lintegral_prod _ (hv.comp measurable_prodMk_left).aemeasurable

theorem marked_positive (h : MarkedCompensation D (Dual.fullIntensity L T) P F N) :
    PositiveCompensation L T P F N := by
  have ht := restrict_marked h Dual.axis_meas
  rw [Dual.restrict_intensity] at ht
  exact ht

set_option maxHeartbeats 800000 in
/-- The uncompleted standard Borel realization. -/
theorem recorded_marked (D : Finset ℤ) (δ : Measure Dual.Raw) [SigmaFinite δ]
    (hδ : δ Source.zeroTime = 0) :
    MarkedCompensation D δ (Source.law D δ) (Source.history D) (Source.noise D) := by
  intro i hi g hg
  have hm := hg.comp (Source.swap_pred D δ)
  have hv := Source.raw_meas (D := D) ⟨i,hi⟩ (hm.mono (Source.field_le D δ) le_rfl)
  have he := Source.graph_integral (D := D) ⟨i,hi⟩ hδ hm
  unfold raw
  exact ⟨hv.aemeasurable,he⟩

set_option maxHeartbeats 800000 in
/-- Completion and right-continuous augmentation preserve the identity
by the independent future of the lifted Poisson source. -/
theorem usual_marked [IsProbabilityMeasure P] [P.IsComplete] [SigmaFinite δ]
    {Y : Ω → Source.Space D} (hy : MeasurePreserving Y P (Source.law D δ))
    (hδ : δ Source.zeroTime = 0) :
    MarkedCompensation D δ P (Source.Lift.usual P (Source.Lift.recorded hy.measurable))
      (Source.Lift.driver Y) := by
  intro i hi g hg
  let G := Source.Lift.usual P (Source.Lift.recorded hy.measurable)
  have hm := hg.comp (Source.Lift.swap_pred G δ)
  have hv := Source.Lift.raw_meas hy.measurable ⟨i,hi⟩
    (hm.mono (Source.Lift.field_le G δ) le_rfl)
  have he := Source.Lift.graph_integral hy ⟨i,hi⟩ hδ hm
  unfold raw
  exact ⟨hv.aemeasurable,he⟩

end SHEUnified.R3

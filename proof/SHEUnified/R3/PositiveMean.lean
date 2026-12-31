import SHEUnified.R3.StoppedMean

open MeasureTheory Set Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {L : Dual.Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Dual.Raw}

/-- The compensator hypothesis on the positive threshold axis only.
It is imposed relative to the filtration used by the stopped chain. -/
def PositiveCompensation (L : Dual.Model D) (T : ℝ≥0) (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (N : ℤ → Ω → Measure Dual.Raw) : Prop :=
  ∀ i ∈ D, ∀ g : Unified.Theory13.Test Ω, Measurable[F.predictable.prod inferInstance] g →
    AEMeasurable (raw (Dual.positive N i) g) P ∧
    (∫⁻ ω, raw (Dual.positive N i) g ω ∂P) =
      ∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂Dual.siteIntensity L T ∂P

/-- Only the compensator is needed off the positive axis. This extension
is a random measure, with no claim that it is a Poisson measure. -/
def extendInput (L : Dual.Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Dual.Raw)
    (i : ℤ) (ω : Ω) : Measure Dual.Raw :=
  Dual.positive N i ω + (Dual.fullIntensity L T).restrict Dual.positiveAxisᶜ

theorem positive_extend (L : Dual.Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Dual.Raw) :
    Dual.positive (extendInput L T N) = Dual.positive N := by
  funext i ω
  unfold Dual.positive extendInput
  simp only [Dual.positive, Measure.restrict_add, Measure.restrict_restrict Dual.axis_meas,
    inter_self, inter_compl_self, Measure.restrict_empty, add_zero]

theorem extend_compensator (H : PositiveCompensation L T P F N) :
    ∀ i ∈ D, HasCompensator P F (clock T) (L.κ.restrict (Ici L.ε)) (extendInput L T N i) := by
  intro i hi g hg
  obtain ⟨hm,he⟩ := H i hi g hg
  let δ := Dual.fullIntensity L T
  let ν := δ.restrict Dual.positiveAxisᶜ
  let v : Ω × Dual.Raw → ℝ≥0∞ := fun z => g ((z.2.1,z.1),z.2.2)
  have hv : Measurable v := hg.comp (Events.swap_meas (F := F))
  let k := fun ω => ∫⁻ p, v (ω,p) ∂ν
  have hk : Measurable k := hv.lintegral_prod_right' (ν := ν)
  have hsplit : raw (extendInput L T N i) g =
      fun ω => raw (Dual.positive N i) g ω + k ω := by
    funext ω
    exact lintegral_add_measure (fun p : Dual.Raw => g ((p.1,ω),p.2)) (Dual.positive N i ω) ν
  rw [hsplit]
  refine ⟨hm.add hk.aemeasurable, ?_⟩
  rw [lintegral_add_left' hm k, he, ← lintegral_add_right' _ hk.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hw : Measurable (fun p : Dual.Raw => v (ω,p)) := hv.comp measurable_prodMk_left
  change (∫⁻ p, v (ω,p) ∂Dual.siteIntensity L T) + (∫⁻ p, v (ω,p) ∂ν) = _
  rw [← Dual.restrict_intensity, ← lintegral_add_measure]
  have hr : (Dual.fullIntensity L T).restrict Dual.positiveAxis + ν = Dual.fullIntensity L T :=
    Measure.restrict_add_restrict_compl Dual.axis_meas
  rw [hr]
  unfold Dual.fullIntensity
  rw [lintegral_prod _ hw.aemeasurable]
  exact lintegral_congr fun s => lintegral_prod _ (hw.comp measurable_prodMk_left).aemeasurable

variable [IsProbabilityMeasure P] {f : ℤ → ℝ} {R : ℝ} {τ : Ω → WithTop ℝ≥0}
    {x u : ℝ≥0 × Ω → ℤ → ℝ}

/-- Stopped mass for an arbitrary input with the paper's positive-axis
compensator. The stopped process already includes the crossing jump. -/
theorem dual_stopped_mean
    (H : PositiveCompensation L T P F N)
    (C : StoppedChain L T P F (Dual.positive N) f R τ x u) :
    Integrable (fun ω => mass D L.l (x (T,ω))) P ∧
      (∫ ω, mass D L.l (x (T,ω)) ∂P) ≤ mass D L.l f := by
  have C' : StoppedChain L T P F (Dual.positive (extendInput L T N)) f R τ x u := by
    rw [positive_extend]
    exact C
  exact stopped_mass_mean (extend_compensator H) (full_axis_chain C')

/-- The single-layer probability estimate used before passage to the
nonexplosive chain. A mass overshoot is allowed. -/
theorem dual_stopped_exit
    (H : PositiveCompensation L T P F N)
    (C : StoppedChain L T P F (Dual.positive N) f R τ x u)
    (hit : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0) → R ≤ mass D L.l (x (T,ω))) :
    P.real {ω | τ ω ≤ (T : WithTop ℝ≥0)} ≤ mass D L.l f / R := by
  have hR : 0 < R :=
    lt_of_le_of_lt (mul_nonneg L.hl.le (Finset.sum_nonneg C.initial)) C.above
  obtain ⟨hi,hb⟩ := dual_stopped_mean H C
  exact exit_bound hR (fun ω h => hit ω h)
    (C.positive.mono fun _ h => mul_nonneg L.hl.le (Finset.sum_nonneg h)) hi hb

end SHEUnified.R3

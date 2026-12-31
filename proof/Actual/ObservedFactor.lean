import Actual.PointLaw
import Actual.StageMean
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Law
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven Tight ProbabilityTheory
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : MarkedPRM δ P F) (B : MarkedPRM δ Q G)
open Slice
variable (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k)
    (hg : γ ∈ Icc (0:ℝ) 1)

/-- A measurable finite restriction of a raw configuration. The arbitrary
zero value is confined to infinite restrictions, a null event. -/
def record (k : ℕ) (t : ℝ≥0) (ν : Measure Point) : Tape := by
  classical
  exact if h : ν (sector k t) < ∞ then
    ⟨ν.restrict (sector k t),⟨by rw [Measure.restrict_apply_univ]; exact h⟩⟩ else 0

theorem record_meas (k : ℕ) (t : ℝ≥0) : Measurable (record k t) := by
  have hr : Measurable (fun ν : Measure Point => ν.restrict (sector k t)) := by
    apply Measure.measurable_measure.mpr
    intro S hS
    simp_rw [Measure.restrict_apply hS]
    exact Measure.measurable_coe (hS.inter (sector_meas _ _))
  have he : (fun ν => (record k t ν).toMeasure) =
      fun ν => if ν (sector k t) < ∞ then ν.restrict (sector k t) else 0 := by
    funext ν
    unfold record
    by_cases h : ν (sector k t) < ∞
    · simp only [h,↓reduceDIte,↓reduceIte]
      rfl
    simp only [h,↓reduceDIte,↓reduceIte]
    rfl
  apply Measurable.subtype_mk (f:=fun ν => (record k t ν).toMeasure)
  rw [he]
  exact Measurable.ite (measurableSet_lt (Measure.measurable_coe (sector_meas _ _))
    measurable_const) hr measurable_const

theorem record_eq {ν : Measure Point} (h : Boxes k ν) (t : ℝ≥0) :
    record k t ν = Driven.history k ν t := by
  have hf : ν (sector k t) < ∞ := lt_of_le_of_lt
    (measure_mono (show sector k t ⊆ region k t from
      fun _ hz => ⟨⟨hz.1,hz.2.1.le⟩,hz.2.2⟩)) (h.2.1 t).lt_top
  apply FiniteMeasure.toMeasure_injective
  unfold record Driven.history
  simp only [hf,↓reduceDIte,clean_eq h]

theorem selection_meas : Measurable (select L) := by
  apply Measure.measurable_measure.mpr
  intro S hS
  simp_rw [select,Measure.map_apply (relabel_meas _) hS,
    Measure.restrict_apply (relabel_meas _ hS)]
  exact Measure.measurable_coe ((relabel_meas _ hS).inter (markSet_meas _))

/-- This identity is for a fixed deterministic time only. The separate
càdlàg theorem retains all random time atoms. -/
theorem absent (t : ℝ≥0) : ∀ᵐ ω ∂P, ∀ᵐ z ∂Driven.observed D L ω, z.1 ≠ t := by
  filter_upwards [D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst
    measurable_const) (time_fibre_null δ t)] with ω hw
  exact (ae_map_iff (relabel_meas L).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const).compl).mpr
      (ae_restrict_of_ae (show ∀ᵐ z ∂D.N ω, z.1 ≠ t from ae_iff.mpr (by simpa using hw)))

theorem no_jump_mass {ν : Measure Point} {w : Point → ℝ} (h : ∀ᵐ z ∂ν, z.1 ≠ t) :
    jumpMass ν w t = 0 := by
  have he : (fun z => ENNReal.ofReal (if z.1 = t then w z else 0)) =ᵐ[ν] 0 :=
    h.mono fun z hz => by simp [hz]
  rw [jumpMass,withDensity_congr_ae he]
  simp

def sampleTests (t : ℝ≥0) (ν : Measure Point) : ArrayR := fun i =>
  ∫ x, (Driven.field (recipe L b hk hg) μ (1/(k:ℝ)) (record k t (select L ν)) t x).toNNReal.val *
    Slice.probe i x

theorem sample_meas (t : ℝ≥0) : Measurable (sampleTests L μ b hk hg t) := by
  apply Measurable.of_eval
  intro i
  have hf : Measurable (fun z : Measure Point × ℝ =>
      Driven.field (recipe L b hk hg) μ (1/(k:ℝ)) (record k t (select L z.1)) t z.2) :=
    (field_meas _ _ _).comp (f:=fun z : Measure Point × ℝ =>
      (record k t (select L z.1),(t:ℝ),z.2))
        ((((record_meas k t).comp (selection_meas L)).comp measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))
  exact ((NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp hf)).mul
    ((Slice.probe i).continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem sample_eq [F.IsComplete P] (ht : 0 < t) :
    readings ∘ observation D L μ b hk hg t =ᵐ[P] sampleTests L μ b hk hg t ∘ D.N := by
  filter_upwards [(boxes D L).1,absent D L t,finite_identity D L μ b hk hg] with ω hν h hX
  have hm := field_at (eval_field (stage_pred D L μ b hk hg) ω) t
  funext i
  simp only [Function.comp_apply,readings,(hX t ht).1,no_jump_mass h,add_zero,
    Paths.densityMeasure,integral_withDensity_eq_integral_smul hm,sampleTests,record_eq hν]
  rfl

end SHEClosed.Actual.Law

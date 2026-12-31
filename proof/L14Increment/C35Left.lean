import L14Increment.C35Average
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint SHEClosed.Conditional
namespace SHEUnified.L14Increment
open Tight Local17.Physical PathSpace L14Amplitude Group12.Increment Marked
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1200000

namespace TimeRead

/-- For a fixed open neighborhood and rational left endpoint there is only one
possible exit time. This avoids any continuity assumption at jump times. -/
theorem exit_unique {E : Type*} (u : ℝ → E) (V : Set E) (q : ℚ) :
    Set.Subsingleton {t : ℝ | (q:ℝ) < t ∧ u t ∉ V ∧ ∀ s ∈ Ioo (q:ℝ) t, u s ∈ V} := by
  intro t ht s hs
  rcases lt_trichotomy t s with a|a|a
  · exact (ht.2.1 (hs.2.2 t ⟨ht.1,a⟩)).elim
  · exact a
  · exact (hs.2.1 (ht.2.2 s ⟨hs.1,a⟩)).elim

theorem left_ae {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] [T1Space E]
    {v : ℝ≥0 → E} (h : IsCadlag v) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), v.leftLim t.toNNReal = v t.toNNReal := by
  obtain ⟨B,hB,_,hb⟩ := TopologicalSpace.exists_countable_basis E
  let u (t : ℝ) := v t.toNNReal
  let S (V : Set E) (q : ℚ) := {t : ℝ | (q:ℝ) < t ∧ u t ∉ V ∧ ∀ s ∈ Ioo (q:ℝ) t, u s ∈ V}
  have hc : (⋃ V ∈ B, ⋃ q : ℚ, S V q).Countable :=
    hB.biUnion (fun V _ => countable_iUnion (fun q => (exit_unique u V q).countable))
  rw [ae_restrict_iff' measurableSet_Ioi,ae_iff]
  apply Set.Countable.measure_zero
  refine hc.mono ?_
  intro t hn
  have hp : 0 < t := by by_contra ht; exact hn (fun he => (ht he).elim)
  have he : v.leftLim t.toNNReal ≠ v t.toNNReal := fun eq => hn (fun _ => eq)
  obtain ⟨V,hV,h₀,h₁⟩ := hb.mem_nhds_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (show v.leftLim t.toNNReal ∈ ({u t} : Set E)ᶜ from he))
  have ht : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((show Continuous Real.toNNReal by fun_prop).tendsto t).mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ hy => (Real.toNNReal_lt_toNNReal_iff hp).mpr hy⟩
  have hv : u ⁻¹' V ∈ 𝓝[<] t :=
    ((h.tendsto_nhdsLT_leftLim _).comp ht) ((hb.isOpen hV).mem_nhds h₀)
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hv
  obtain ⟨q,haq,hqt⟩ := exists_rat_btwn (show a < t from ha)
  exact mem_iUnion₂.mpr ⟨V,hV,mem_iUnion.mpr ⟨q,hqt,fun hu => h₁ hu rfl,
    fun s hs => ha' ⟨haq.trans hs.1,hs.2⟩⟩⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {v : Paths.Field Ω}

theorem right_density (h : Paths.WeakData P F α μ X v) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (X t.toNNReal ω : Measure ℝ) = Paths.densityMeasure (v t.toNNReal ω) := by
  let : SecondCountableTopology (FiniteMeasure ℝ) := SHEClosed.Actual.Slice.measure_countable
  filter_upwards [h.cadlag,Measure.ae_ae_of_ae_prod h.leftDensity] with ω hc hd
  filter_upwards [hd,left_ae hc] with t ht he
  change ((fun s => X s ω).leftLim t.toNNReal : Measure ℝ) =
      Paths.densityMeasure (v t.toNNReal ω) at ht
  rw [he] at ht
  exact ht

theorem right_pair (h : Paths.WeakData P F α μ X v) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ g : ℝ →ᵇ ℝ,
      Gaussian.pair (X t.toNNReal ω) g = ∫ y, (v t.toNNReal ω y:ℝ) * g y := by
  filter_upwards [right_density h] with ω hd
  filter_upwards [hd] with t ht
  intro g
  have hm : Measurable (v t.toNNReal ω) :=
    value_meas_field h.predictable measurable_const measurable_const measurable_id
  rw [Gaussian.pair,ht,Paths.densityMeasure,integral_withDensity_eq_integral_smul hm]
  simp only [NNReal.smul_def,smul_eq_mul]

end TimeRead
end SHEUnified.L14Increment

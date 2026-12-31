import Unified.Theory05.RealClock
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable [F.IsComplete P]

theorem limit_meas {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hg : ∀ n, Measurable[F t] (g n))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (f ω))) :
    Measurable[F t] f := by
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((Measurable.liminf hg) hA)
  filter_upwards [hl] with ω h
  exact show f ω ∈ A ↔ liminf (fun n => g n ω) atTop ∈ A from by rw [h.liminf_eq]

variable [IsProbabilityMeasure P]

/-- Round up by the Foundation dense clocks and pass conditional expectations
to the limit in L¹. No bound on the original martingale is needed. -/
theorem sample_limit (hm : Martingale X F P) (hc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω))
    (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    Measurable[F t] (stoppedProcess X τ t) ∧ Integrable (stoppedProcess X τ t) P ∧
    ∀ A, MeasurableSet[((isStoppingTime_const F t).min hτ).measurableSpace] A →
      (∫ ω in A, stoppedProcess X τ t ω ∂P) = ∫ ω in A, X t ω ∂P := by
  let ρ (n : ℕ) (ω : Ω) := min (t : WithTop ℝ≥0) (upperStop τ n ω)
  have hr (n) : IsStoppingTime F (ρ n) :=
    (isStoppingTime_const F t).min (upperStop_isStoppingTime hτ n)
  have hb (n) (ω) : ρ n ω ≤ (t:WithTop ℝ≥0) := min_le_left ..
  have hcnt (n) : (range (ρ n)).Countable := by
    exact ((upperStop_finite τ n).image (min (t : WithTop ℝ≥0))).countable.mono
      (by rintro _ ⟨ω,rfl⟩; exact ⟨_,⟨ω,rfl⟩,rfl⟩)
  let Y (n : ℕ) := P[X t | (hr n).measurableSpace]
  have he (n) : stoppedValue X (ρ n) =ᵐ[P] Y n :=
    hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hr n) (hb n) (hcnt n)
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (stoppedProcess X τ t ω)) := by
    filter_upwards [hc,ae_all_iff.mpr he] with ω hw hω
    have ht := (tendsto_const_nhds (x := (t:WithTop ℝ≥0))).min (upperStop_tendsto τ ω)
    have hn : min (t:WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
      ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
    exact ((hw.continuousAt.tendsto.comp ((WithTop.tendsto_untopA hn).comp ht)) :
      Tendsto (fun n => stoppedValue X (ρ n) ω) _ _).congr hω
  have hu : UniformIntegrable Y 1 P := (hm.integrable t).uniformIntegrable_condExp
    (fun n => (hr n).measurableSpace_le)
  have hi := hu.integrable_of_ae_tendsto hl
  refine ⟨limit_meas (fun n => (stronglyMeasurable_condExp.mono
    ((hr n).measurableSpace_le_of_le_const (hb n))).measurable) hl,hi,?_⟩
  intro A hA
  have hlim := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hu.aestronglyMeasurable
    (memLp_one_iff_integrable.mpr hi) hu.1 hl
  have hiY (n) : Integrable (Y n) P := integrable_condExp
  have hset := tendsto_setIntegral_of_L1 _ hi.1 (Eventually.of_forall hiY)
    (by
      apply hlim.congr'
      exact Eventually.of_forall fun n =>
        eLpNorm_one_eq_lintegral_eNorm ((hiY n).1.sub hi.1)) A
  refine tendsto_nhds_unique hset (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  exact (setIntegral_condExp (hr n).measurableSpace_le (hm.integrable t)
    (((isStoppingTime_const F t).min hτ).measurableSpace_mono (hr n)
      (fun ω => min_le_min le_rfl (upperStop_ge τ n ω)) A hA)).symm

theorem sample (hm : Martingale X F P) (hc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω))
    (hτ : IsStoppingTime F τ) : Martingale (stoppedProcess X τ) F P := by
  have hh := sample_limit hm hc hτ
  refine ⟨fun t => (hh t).1.stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hh t).2.1
    (fun _ _ _ => (hh s).2.1.integrableOn) ?_ (hh s).1.aestronglyMeasurable).symm
  intro A hA _
  let B := A ∩ {ω | τ ω ≤ s}
  have hb : MeasurableSet[F s] B := hA.inter (hτ s)
  have hu : MeasurableSet[F s] (A \ B) := MeasurableSet.diff hA hb
  have hx : MeasurableSet[((isStoppingTime_const F t).min hτ).measurableSpace] (A \ B) := by
    refine ⟨le_iSup F s _ hu,fun u => ?_⟩
    rcases le_or_gt s u with h|h
    · exact (F.mono h _ hu).inter (((isStoppingTime_const F t).min hτ) u)
    · have he : (A \ B) ∩ {ω | min (t:WithTop ℝ≥0) (τ ω) ≤ u} = ∅ := by
        ext ω
        simp only [mem_inter_iff,Set.mem_sdiff,mem_ofPred_eq,B,mem_empty_iff_false,iff_false]
        rintro ⟨⟨ha,hn⟩,hle⟩
        exact (not_le.mpr (lt_min (WithTop.coe_lt_coe.mpr (h.trans_le hst))
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h)
            (le_of_not_gt fun e => hn ⟨ha,e.le⟩)))) hle
      rw [he]
      exact @MeasurableSet.empty Ω (F u)
  have he := (hh t).2.2 _ hx
  rw [← hm.setIntegral_eq hst hu] at he
  have hs : (∫ ω in A \ B, stoppedProcess X τ s ω ∂P) = ∫ ω in A \ B, X s ω ∂P := by
    apply setIntegral_congr_fun (F.le s _ hu)
    exact fun ω h => stoppedProcess_eq_of_le (le_of_not_gt fun e => h.2 ⟨h.1,e.le⟩)
  have he' := hs.trans he.symm
  have hB : (∫ ω in B, stoppedProcess X τ s ω ∂P) = ∫ ω in B, stoppedProcess X τ t ω ∂P := by
    apply setIntegral_congr_fun (F.le s _ hb)
    intro ω h
    rw [stoppedProcess_eq_of_ge h.2,stoppedProcess_eq_of_ge (h.2.trans (WithTop.coe_le_coe.mpr hst))]
  rw [setIntegral_sdiff (F.le s _ hb) (hh s).2.1.integrableOn inter_subset_left,
    setIntegral_sdiff (F.le s _ hb) (hh t).2.1.integrableOn inter_subset_left,hB] at he'
  exact sub_left_inj.mp he'

#print axioms sample
end Theory05.Walsh.Grid

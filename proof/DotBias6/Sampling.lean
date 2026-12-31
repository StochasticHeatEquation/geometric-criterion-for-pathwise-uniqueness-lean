import Unified.Local16.Optional
import SheTheorem.StoppingApproximation
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section
namespace DotBias6
/-! Right-continuous sampling. Adapted from Unified.Theory05.GridSampling at
710c9d1. UI is used only for projections of the one terminal random variable. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

theorem limit_meas [F.IsComplete P] {g : ℕ → Ω → ℝ} {f : Ω → ℝ}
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
theorem sample_limit (hm : Martingale X F P) (hc : ∀ᵐ ω ∂P, IsCadlag (fun u => X u ω))
    (hτ : IsStoppingTime F τ) (t : ℝ≥0) :
    (F.IsComplete P → Measurable[F t] (stoppedProcess X τ t)) ∧ Integrable (stoppedProcess X τ t) P ∧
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
    let b := min (t : WithTop ℝ≥0) (τ ω)
    have hl : Tendsto (fun n => (ρ n ω).untopA) atTop (𝓝[≥] b.untopA) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(WithTop.tendsto_untopA hn).comp ht, ?_⟩
      exact Eventually.of_forall fun n =>
        WithTop.untopA_mono ((hb n ω).trans_lt (WithTop.coe_lt_top t)).ne
          (min_le_min le_rfl (upperStop_ge τ n ω))
    exact (((continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous b.untopA)).tendsto.comp hl) :
      Tendsto (fun n => stoppedValue X (ρ n) ω) _ _).congr hω
  have hu : UniformIntegrable Y 1 P := (hm.integrable t).uniformIntegrable_condExp
    (fun n => (hr n).measurableSpace_le)
  have hi := hu.integrable_of_ae_tendsto hl
  refine ⟨?_,hi,?_⟩
  · intro hcomplete
    letI : F.IsComplete P := hcomplete
    exact limit_meas (fun n => (stronglyMeasurable_condExp.mono
      ((hr n).measurableSpace_le_of_le_const (hb n))).measurable) hl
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

open Unified.Local16 Unified.Local16.Bias

theorem mean_at_stop (hm : Martingale X F P)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun u => X u ω))
    (hτ : IsStoppingTime F τ) (ht : ∀ ω, τ ω ≤ (t : WithTop ℝ≥0)) :
    Integrable (stoppedValue X τ) P ∧
    (∫ ω, stoppedValue X τ ω ∂P) = ∫ ω, X 0 ω ∂P := by
  have H := (sample_limit hm hc hτ t).2
  have e : stoppedProcess X τ t = stoppedValue X τ := by
    funext ω
    exact stoppedProcess_eq_of_ge (ht ω)
  have h := H.2 univ MeasurableSet.univ
  have h' := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, e] at h
  rw [setIntegral_univ, setIntegral_univ] at h'
  exact ⟨e ▸ H.1, h.trans h'.symm⟩

/-- A selected arrival may have an arbitrary assigned time outside G. -/
theorem sample_event [F.IsComplete P] {G : Set Ω} {r : Ω → ℝ≥0} {T : ℝ≥0}
    (hm : Martingale X F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun u => X u ω))
    (ht : ∀ ω ∈ G, r ω ≤ T)
    (hG : ∀ u, MeasurableSet[F u] (G ∩ {ω | r ω ≤ u})) :
    AEMeasurable (G.indicator (fun ω => ENNReal.ofReal (X (r ω) ω))) P ∧
    law P X T G = ∫⁻ ω in G, ENNReal.ofReal (X (r ω) ω) ∂P := by
  classical
  let ρ : Ω → WithTop ℝ≥0 := fun ω => if ω ∈ G then ↑(r ω) else ⊤
  have ef (u : ℝ≥0) : {ω | ρ ω ≤ ↑u} = G ∩ {ω | r ω ≤ u} := by
    ext ω
    by_cases h : ω ∈ G
    · simp only [mem_setOf_eq,ρ,ite_eq_left h,mem_inter_iff,h,true_and]
      exact WithTop.coe_le_coe
    · simp only [mem_setOf_eq,ρ,ite_eq_right h,mem_inter_iff,h,false_and,iff_false]
      exact (WithTop.coe_lt_top u).not_ge
  have hs : IsStoppingTime F ρ := by
    intro u
    rw [ef]
    exact hG u
  have hg : MeasurableSet[F T] G := by
    simpa only [inter_eq_self_of_subset_left (show G ⊆ {ω | r ω ≤ T} from ht)] using hG T
  have ha : MeasurableSet[((isStoppingTime_const F T).min hs).measurableSpace] G := by
    refine ⟨le_iSup F T _ hg, fun u => ?_⟩
    rcases le_or_gt T u with h|h
    · exact (F.mono h _ hg).inter (((isStoppingTime_const F T).min hs) u)
    · have h' : G ∩ {ω | min (T : WithTop ℝ≥0) (ρ ω) ≤ ↑u} =
          G ∩ {ω | r ω ≤ u} := by
        ext ω
        by_cases hω : ω ∈ G
        · have ht' := WithTop.coe_le_coe.mpr (ht ω hω)
          simp only [mem_inter_iff,hω,true_and,mem_setOf_eq,ρ,ite_eq_left hω]
          change min (T : WithTop ℝ≥0) ↑(r ω) ≤ ↑u ↔ r ω ≤ u
          rw [min_eq_right ht']
          exact WithTop.coe_le_coe
        · simp [hω]
      rw [h']
      exact hG u
  obtain ⟨hm',hi,he⟩ := sample_limit hm hc hs T
  have hg' := F.le T _ hg
  have eq (ω : Ω) (hω : ω ∈ G) : stoppedProcess X ρ T ω = X (r ω) ω := by
    have h : ρ ω ≤ (T : WithTop ℝ≥0) := by
      simp only [ρ,ite_eq_left hω]
      exact WithTop.coe_le_coe.mpr (ht ω hω)
    rw [stoppedProcess_eq_of_ge h]
    simp only [ρ,ite_eq_left hω]
    rfl
  have hn' : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess X ρ T ω := hn.mono fun _ h => h _
  constructor
  · have hme := ((hm' inferInstance).mono (F.le T) le_rfl).ennreal_ofReal.indicator hg'
    refine hme.aemeasurable.congr (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ G
    · simp only [indicator_of_mem h,eq ω h]
    · simp only [indicator_of_notMem h]
  · rw [event hm hn le_rfl hg, ← he G ha, ofReal_integral_eq_lintegral_ofReal
        hi.integrableOn (ae_restrict_of_ae hn')]
    exact setLIntegral_congr_fun hg' fun ω hω => congrArg ENNReal.ofReal (eq ω hω)

#print axioms sample_limit
#print axioms mean_at_stop
#print axioms sample_event
end DotBias6

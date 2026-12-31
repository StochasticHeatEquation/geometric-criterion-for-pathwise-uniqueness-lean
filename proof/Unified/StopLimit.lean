import Unified.StopPartition
import Unified.StopGrid
import Unified.StopLower
import Unified.TailInterface

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {G : Set Ω} {τ : Ω → ℝ≥0} {C : ℝ≥0∞}

theorem event_meas (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) :
    MeasurableSet G := by
  have he : G = ⋃ n : ℕ, G ∩ {ω | τ ω ≤ n} := by
    refine Subset.antisymm (fun ω hw => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨n,hn⟩ := exists_nat_gt (τ ω)
    exact mem_iUnion.mpr ⟨n,hw,hn.le⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => F.le _ _ (hG n)

theorem stop_majorant (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t}))
    {f g : ℝ≥0 → Ω → ℝ≥0∞} (hf : ∀ r, Measurable (f r))
    (hl : ∀ (ω : Ω) (d : ℕ → ℝ≥0), (∀ n, τ ω ≤ d n) → Tendsto d atTop (𝓝 (τ ω)) →
      f (τ ω) ω ≤ liminf (fun n => f (d n) ω) atTop)
    (hg : ∀ ω, Antitone fun r => g r ω)
    (h : ∀ r A, MeasurableSet[F r] A →
      (∫⁻ ω in A, f r ω ∂P) ≤ C * ∫⁻ ω in A, g r ω ∂P) :
    ∃ k : Ω → ℝ≥0∞, Measurable k ∧ (∀ ω ∈ G, f (τ ω) ω ≤ k ω) ∧
      (∫⁻ ω, k ω ∂P) ≤ C * ∫⁻ ω in G, g (τ ω) ω ∂P := by
  have hm := event_meas hG
  obtain ⟨d,hd,hu,ht,he⟩ := grid_exists_of_event hG
  let v := fun n => G.indicator fun ω => f (d n ω) ω
  have hv : ∀ n, Measurable (v n) := fun n => partition_meas (hd n) hm (he n) hf
  refine ⟨_, Measurable.liminf hv, ?_, (lintegral_liminf_le hv).trans ?_⟩
  · intro ω hw
    simpa only [v,indicator_of_mem hw] using hl ω (fun n => d n ω) (fun n => hu n ω) (ht ω)
  · refine (liminf_le_limsup).trans (limsup_le_of_le (h := .of_forall fun n => ?_))
    unfold v
    rw [lintegral_indicator hm]
    exact (partition_bound (hd n) hm (he n) h).trans
      (mul_le_mul_right (lintegral_mono fun ω => hg ω (hu n ω)) C)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {M : ℝ≥0 → Ω → E} {T : ℝ≥0} {H : ℝ≥0 → Ω → ℝ → E}
  {a q : ℝ}

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem clock_anti (H : ℝ≥0 → Ω → ℝ → E) (a : ℝ) (T : ℝ≥0) (ω : Ω) :
    Antitone fun r => clock a r T H ω := fun _ _ h =>
  lintegral_mono_set (Ioc_subset_Ioc_left (show (_:ℝ) ≤ _ from h))

variable [InnerProductSpace ℝ E] [CompleteSpace E]
theorem stopped_moment (hm : Adapted F M) (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) (ha : 0 < a) (hq : 0 < q)
    (h : ∀ r A, MeasurableSet[F r] A →
      (∫⁻ ω in A, maximum r T M ω ^ q ∂P) ≤ C * ∫⁻ ω in A, clock a r T H ω ^ (q/a) ∂P) :
    (∫⁻ ω in G, maximum (τ ω) T M ω ^ q ∂P) ≤
      C * ∫⁻ ω in G, clock a (τ ω) T H ω ^ (q/a) ∂P := by
  obtain ⟨k,_,hk,hb⟩ := stop_majorant (P:=P)
    (f:=fun r ω => maximum r T M ω ^ q) (g:=fun r ω => clock a r T H ω ^ (q/a))
    hG (fun r => (maximum_meas hm hc r T).pow_const q)
    (fun ω _ hd ht => maximum_rpow_le_liminf hc T ω hd ht hq)
    (fun ω _ _ hr => ENNReal.rpow_le_rpow (clock_anti H a T ω hr) (by positivity)) h
  exact (setLIntegral_mono' (event_meas hG) hk).trans ((setLIntegral_le_lintegral G k).trans hb)


theorem stopped_tail (hm : Adapted F M) (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (hG : ∀ t, MeasurableSet[F t] (G ∩ {ω | τ ω ≤ t})) {l L : ℝ≥0∞}
    (h : ∀ r A, MeasurableSet[F r] A →
      P (A ∩ {ω | l < maximum r T M ω}) ≤ C * ∫⁻ ω in A, min 1 (clock a r T H ω / L) ∂P) :
    P (G ∩ {ω | l < maximum (τ ω) T M ω}) ≤
      C * ∫⁻ ω in G, min 1 (clock a (τ ω) T H ω / L) ∂P := by
  let U := fun r => {ω | l < maximum r T M ω}
  let f := fun r => (U r).indicator (1 : Ω → ℝ≥0∞)
  have hu (r) : MeasurableSet (U r) := measurableSet_lt measurable_const (maximum_meas hm hc r T)
  have hl (ω : Ω) (d : ℕ → ℝ≥0) (hd : ∀ n, τ ω ≤ d n) (ht : Tendsto d atTop (𝓝 (τ ω))) :
      f (τ ω) ω ≤ liminf (fun n => f (d n) ω) atTop := by
    by_cases hw : ω ∈ U (τ ω)
    · refine le_liminf_of_le (h := ?_)
      filter_upwards [eventually_lt_maximum hc T ω hd ht (l:=l) hw] with n hn
      simp only [f,indicator_of_mem hw,indicator_of_mem (show ω ∈ U (d n) from hn),le_refl]
    · simp [f,hw]
  obtain ⟨k,hk,he,hb⟩ := stop_majorant (P:=P) (C:=C) (f:=f)
    (g:=fun r ω => min 1 (clock a r T H ω / L)) hG
    (fun r => measurable_const.indicator (hu r)) hl
    (fun ω _ _ hr => min_le_min le_rfl (ENNReal.div_le_div_right (clock_anti H a T ω hr) _))
    (by
      intro r A hA
      unfold f
      rw [setLIntegral_indicator (hu r), inter_comm]
      simp only [Pi.one_apply, setLIntegral_one]
      exact h r A hA)
  have hmk := mul_meas_ge_le_lintegral (μ:=P) hk 1
  rw [one_mul] at hmk
  refine (measure_mono ?_).trans (hmk.trans hb)
  intro ω hw
  change 1 ≤ k ω
  simpa only [f,indicator_of_mem (show ω ∈ U (τ ω) from hw.2),Pi.one_apply]
    using he ω hw.1
end Unified.Tail

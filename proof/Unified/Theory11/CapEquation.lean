import Unified.Theory11.CapNoise

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {V : ℕ → Ω → Path D} {τ : Ω → WithTop ℝ≥0} {Y : Ω → Path D}

lemma drift_converges (P : Model D) (c : ℝ) (i : ↥D) {v : ℕ → Path D}
    (hc : ∀ n, IsCadlag (v n)) (hx : IsCadlag x)
    (hu : TendstoUniformlyOn v x atTop (Iic T)) (ht : t ≤ T) :
    Tendsto (fun n => ∫ r in Ioc 0 t, drift P c (v n r) i ∂clock) atTop
      (𝓝 (∫ r in Ioc 0 t, drift P c (x r) i ∂clock)) := by
  obtain ⟨K,hk⟩ := drift_lipschitz P c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hε ((K:ℝ) * clock.real (Ioc 0 t))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  rw [dist_eq_norm,← integral_sub (drift_int P c t i (hc n)) (drift_int P c t i hx)]
  rw [mul_assoc,mul_comm _ δ,← mul_assoc] at hd
  apply lt_of_le_of_lt _ hd
  apply norm_setIntegral_le_of_norm_le_const (by rw [clock_Ioc (show (0:ℝ≥0) ≤ t from bot_le)]; finiteness)
  intro r hr
  rw [← dist_eq_norm]
  apply (dist_le_pi_dist _ _ i).trans
  apply (hk.dist_le_mul _ _).trans
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_left (hn r (mem_Iic.mpr (hr.2.trans ht))).le K.val_nonneg

def balance (P : Model D) (c : ℝ) (i : ↥D) (X : Ω → Path D)
    (τ : Ω → WithTop ℝ≥0) (t u : ℝ≥0) (ω : Ω) :=
  haltPath X τ ω (min u t) i - X ω 0 i -
    ∫ v in Ioc 0 (min u t), velocity P c (haltPath X τ ω) (τ ω) i v ∂clock

omit m in
lemma balance_cadlag (P : Model D) (c : ℝ) (i : ↥D) (ω : Ω)
    (hc : IsCadlag (X ω)) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    IsCadlag (fun u => balance P c i X τ t u ω) := by
  let f := velocity P c (haltPath X τ ω) (τ ω) i
  have hi : IntegrableOn f (Ioc 0 t) clock := by
    unfold f
    rw [velocity_halt]
    exact (drift_int P c t i hc).indicator (allowed_meas _)
  have h := intervalIntegral.continuousOn_primitive_interval' ((clock_pull _ t).2 hi) left_mem_uIcc
  rw [uIcc_of_le (show (0:ℝ) ≤ ↑t from t.val_nonneg)] at h
  have hp : Continuous (fun u => ∫ v in Ioc 0 (min u t), f v ∂clock) := by
    simp_rw [(clock_pull f _).1]
    exact h.comp_continuous (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
      (fun u => ⟨(min u t).val_nonneg,min_le_right u t⟩)
  have hh : IsCadlag (fun u => haltPath X τ ω (min u t) i) := by
    simp_rw [min_comm (b := t)]
    exact (Unified.Tail.cadlag_min (halt_cadlag hc (τ ω)) t).continuous_comp (continuous_apply i)
  exact (hh.sub IsCadlag.const).sub hp.isCadlag

theorem balance_version (q : Cutoffs α M) (hv : ∀ n, Driven P N (q.d n) M T a (V n))
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) (h : Approx μ T V X)
    (hx : Regular F a X) (hτ : IsStoppingTime F τ) (ht : t ≤ T)
    (i : ↥D) (hp : MarkedPredictable F (field P 0 t 0 M i (haltPath X τ)))
    (hf : MemLp (field P 0 t 0 M i (haltPath X τ)) 2 (μ.prod (intensity α))) (u : ℝ≥0) :
    balance P (compensation α M) i X τ t u =ᵐ[μ]
      N.process (hp.stopped hτ) (stopped_memLp hτ hf) u := by
  apply cap_integral q hv ia h hx hτ bot_le ht i hp hf u
  filter_upwards [h.uniform,ae_all_iff.mpr fun n => raw_read (hv n) (q.pos n) (q.lt n) i τ,
    ae_all_iff.mpr fun n => (total_version (hv n) hτ (q.pos n) (q.lt n) ia ht i).2 u]
    with ω hw hr he
  have ht' : cut (τ ω) (min u t) ≤ T := (cut_le _ _).trans ((min_le_right _ _).trans ht)
  have hd := drift_converges P (compensation α M) i (fun n => (hv n).paths ω) (hx.paths ω) hw ht'
  have hb := tendsto_pi_nhds.mp (hw.tendsto_at (mem_Iic.mpr ht')) i
  unfold balance
  rw [velocity_read,hx.starts]
  refine ((hb.sub (tendsto_const_nhds (x := a ω i))).sub hd).congr' ?_
  filter_upwards with n
  rw [← he n,total,hr n t ht u,velocity_read]
  rfl


/-- Limit on every deterministic slab, including the endpoint of the stopping time. -/
theorem cap_layer (q : Cutoffs α M) (hv : ∀ n, Driven P N (q.d n) M T a (V n))
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) (h : Approx μ T V X)
    (hx : Regular F a X) (hτ : IsStoppingTime F τ) :
    Layer P N 0 M T τ (haltPath X τ) := by
  have hc (ω) : IsCadlag (haltPath X τ ω) := halt_cadlag (hx.paths ω) _
  have hM := (q.pos 0).trans (q.lt 0)
  obtain ⟨S,hS⟩ := cap_size q hv ia h
  have hm := adapted_pred (halt_adapted hx.adapted hx.paths hτ) hc P 0 M
  have hi (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) (i : ↥D) :
      MemLp (field P s t 0 M i (haltPath X τ)) 2 (μ.prod (intensity α)) :=
    cap_mem hM hst ht i hc (hm s t i).measurable (cover_cut hS τ le_rfl)
  refine ⟨hτ,ae_of_all _ hc,?_⟩
  intro s t hst ht i
  have hs := hst.trans ht
  let B := balance P (compensation α M) i X τ
  refine ⟨hm s t i,hi s t hst ht i,fun u => B t u - B s u,?_,?_,?_⟩
  · filter_upwards with ω
    exact (balance_cadlag P _ i ω (hx.paths ω) τ t).sub
      (balance_cadlag P _ i ω (hx.paths ω) τ s)
  · intro u
    have hb (r) (hr : r ≤ T) := balance_version q hv ia h hx hτ hr i (hm 0 r i)
      (hi 0 r bot_le hr i) u
    refine ((hb t ht).sub (hb s hs)).trans (process_diff _ _ _ _ _ _ ?_ u)
    funext p
    by_cases hp : p ∈ untilSet τ
    · have hz : 0 < p.2.1 := hp.1
      rcases lt_or_ge s p.2.1 with hq|hq
      · simp [stopped,hp,field,noise,hz,hq,hq.not_ge]
      · simp [stopped,hp,field,noise,hz,hq,hq.not_gt,hq.trans hst]
    · simp [stopped,hp]
  · filter_upwards with ω u hu
    let W := velocity P (compensation α M) (haltPath X τ ω) (τ ω) i
    have hw : IntegrableOn W (Ioc 0 T) clock := by
      unfold W
      rw [velocity_halt]
      exact (drift_int P _ T i (hx.paths ω)).indicator (allowed_meas _)
    refine ⟨hw.mono_set (Ioc_subset_Ioc bot_le (hu.2.trans ht)),?_⟩
    simp only [Pi.sub_apply,B,balance,min_eq_left hu.2,min_eq_right hu.1]
    have hd := integral_diff hw hu.1 (hu.2.trans ht)
    unfold W at hd
    linarith


end Unified.Theory11

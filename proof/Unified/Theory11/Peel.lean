import Unified.Theory11.Arrival
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


variable {p : Ω → Point} {σ : Ω → ℝ≥0} {Z : Ω → Path D}

/-- Remove exactly the update evaluated at the original left state. -/
def peeled (P : Model D) (M : ℝ) (r : Ω → ℝ≥0) (p : Ω → Point) (X : Ω → Path D)
    (ω : Ω) := X ω (r ω) - (raiseAt P M (p ω) (pre (X ω) (r ω)) - pre (X ω) (r ω))

lemma peeled_meas (c : Cut P N M σ r p) (h : FullAfter P N τ T a X) :
    Measurable[c.stop.measurableSpace] (peeled P M r p X) := by
  have hp : IsStronglyPredictable F (fun v ω => pre (X ω) v) := h.pred.stronglyMeasurable
  have hu : Measurable[c.stop.measurableSpace] (fun ω => pre (X ω) (r ω)) :=
    measurable_stoppedValue hp.isStronglyProgressive c.stop
  have hx := sample_vector c.stop h.adapted h.paths
  have hs := c.seen
  let : MeasurableSpace Ω := c.stop.measurableSpace
  exact hx.sub ((raise_meas P M hs hu).sub hu)

omit m in
lemma future_as_diff (P : Model D) (M : ℝ) (i : ↥D) (T : ℝ≥0) (τ : Ω → ℝ≥0) (X : Ω → Path D) :
    futureField P τ T M i X =
      stopped (fun ω => ((τ ω + T : ℝ≥0) : WithTop ℝ≥0)) (capped P M i X) -
      stopped (fun ω => (τ ω : WithTop ℝ≥0)) (capped P M i X) := by
  funext z
  simp only [futureField,noise,capped,amp,stopped,indicator,untilSet,mem_ofPred_eq,Pi.sub_apply,
    WithTop.coe_le_coe,mem_Ioc]
  have h0 : 0 ≤ τ z.1 := bot_le
  have h1 : τ z.1 ≤ τ z.1 + T := le_self_add
  split_ifs <;> grind

theorem future_exists [F.IsComplete μ] [F.IsRightContinuous]
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (N : MarkedPRM α μ F)
    (P : Model D) (T : ℝ≥0) (hM : 0 < M) (i : ↥D) (h : Regular F b Y) :
    ∃ I, Compensated N (futureField P σ T M i Y) I ∧ Adapted F I ∧
      ∀ ω, IsCadlag (fun t => I t ω) := by
  have hp := capped_pred h P M i
  have hg : MarkedPredictable F (futureField P σ T M i Y) := by
    rw [future_as_diff]
    exact Measurable.sub (hp.stopped (Unified.Shift.stopping hσ T)) (hp.stopped hσ)
  have hc : LocalCost α μ (futureField P σ T M i Y) := by
    intro t
    filter_upwards [capped_cost (α := α) (μ := μ) h P hM i t] with ω hw
    apply lt_of_le_of_lt _ hw
    apply lintegral_mono
    intro q
    by_cases hs : q.1 ∈ Ioc (σ ω) (σ ω+T)
    · have h0 : 0 < q.1 := lt_of_le_of_lt bot_le hs.1
      have he : futureField P σ T M i Y (ω,q) = capped P M i Y (ω,q) := by
        simp [futureField,noise,capped,amp,hs,h0]
      exact le_of_eq (congrArg cost he)
    · simp [futureField,noise,hs]
  obtain ⟨I,hi,ha,_,hh⟩ := (N.exists_compensated_iff hg).mpr hc
  exact ⟨I,hi,ha,hh⟩

lemma heat_between (h : FullAfter P N τ T a X) (i : ↥D)
    (hi : Compensated N (whole P i X) I) [F.IsComplete μ] :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, τ ω ≤ s → s ≤ t → t ≤ τ ω+T →
      X ω t i = X ω s i + (∫ v in Ioc s t, heat P (X ω v) i ∂clock) + (I t ω - I s ω) := by
  obtain ⟨J,hj,_,_,he⟩ := h.equation i
  filter_upwards [hi.unique hj,he] with ω hw hh s t hs ht hu
  have hd := setIntegral_union (f := fun v => heat P (X ω v) i) (μ := clock)
    (Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
    (heat_int P i (h.paths ω) (τ ω) s) (heat_int P i (h.paths ω) s t)
  rw [Ioc_union_Ioc_eq_Ioc hs ht] at hd
  rw [hw,hw]
  linarith only [hd,(hh s ⟨hs,ht.trans hu⟩).2,(hh t ⟨hs.trans ht,hu⟩).2]

/-- Up to the right end of a single slab, undoing a possible mark at that
end recovers the original capped equation, on the same noise. -/
theorem peeled_equation [F.IsComplete μ] [F.IsRightContinuous]
    (h : FullAfter P N τ T a X) (c : Cut P N M σ r p) (hM : 0 < M)
    (hs : ∀ ω, τ ω ≤ σ ω) (ht : ∀ ω, r ω ≤ τ ω+T) (hy : Regular F b Y)
    (he : ∀ ω, EqOn (X ω) (Y ω) (Ico (σ ω) (r ω)))
    (hr : ∀ ω, Y ω (r ω) = peeled P M r p X ω) (i : ↥D)
    (hi : Compensated N (futureField P σ T M i Y) I) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (σ ω) (r ω),
      Y ω t i = X ω (σ ω) i + (∫ v in Ioc (σ ω) t, drift P (compensation α M) (Y ω v) i ∂clock) +
        (I t ω - I (σ ω) ω) := by
  have hx : Regular F (fun ω => X ω 0) X := ⟨h.adapted,h.paths,fun _ => rfl⟩
  obtain ⟨K,J,hk,_,_,hj,hv⟩ := whole_integral hx N P hM i
  filter_upwards [heat_between h i hk,hv,increment_agree hi hj,coarse_increment hx N P hM i,
    c.one] with ω hh hw hl hd ho t hu
  have hT := hu.2.trans (ht ω)
  have hb := (he ω).symm.mono (Ico_subset_Ico le_rfl hu.2)
  have heq := hl _ _ hu.1 (local_capped P M i (hy.paths ω) (h.paths ω) hb
    (hT.trans (add_le_add_left (hs ω) T)))
  have hd' := drift_split P (compensation α M) i (hy.paths ω) (h.paths ω) hb
  have hx' := hh _ _ (hs ω) hu.1 hT
  rw [hw,hw] at hx'
  rcases hu.2.lt_or_eq with hlt|h'
  · have hc := hd _ _ hu.1 0 (one_before ho hlt)
    rw [raise_zero P hM] at hc
    rw [← he ω (show t ∈ Ico (σ ω) (r ω) from ⟨hu.1,hlt⟩)]
    linarith only [hc,hx',heq,hd']
  subst t
  rw [hr,peeled,Pi.sub_apply,Pi.sub_apply]
  linarith only [hd _ _ (c.le ω) _ ho,hx',heq,hd']


/-- Continue the peeled state by an ordinary capped restart. This lets
capped pathwise uniqueness operate on an interval of random length. -/
theorem cap_extension [F.IsComplete μ] [F.IsRightContinuous]
    (h : FullAfter P N τ T a X) (c : Cut P N M σ r p) (hM : 0 < M)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
    (hs : ∀ ω, τ ω ≤ σ ω) (ht : ∀ ω, r ω ≤ τ ω+T)
    (hz : ∀ ω, σ ω = r ω → p ω = 0) :
    ∃ Y, After P N σ T M (fun ω => X ω (σ ω)) Y ∧
      (∀ ω, EqOn (X ω) (Y ω) (Ico (σ ω) (r ω))) ∧
      ∀ᵐ ω ∂μ, X ω (r ω) = nextStart P M r p Y ω := by
  obtain ⟨Z,hZ⟩ := after_exists c.stop N P T hM (peeled_meas c h)
  let Y := spliceAt r X Z
  have hy : Regular F (fun ω => Y ω 0) Y :=
    ⟨spliceAt_adapted c.stop h.adapted hZ.adapted,
      fun ω => spliceAt_cadlag (h.paths ω) (hZ.paths ω) _,fun _ => rfl⟩
  have he (ω) : EqOn (X ω) (Y ω) (Ico (σ ω) (r ω)) :=
    fun _ h => (ite_eq_right h.2.not_ge).symm
  have he' (ω) (t : ℝ≥0) (ht : r ω ≤ t) : Y ω t = Z ω t := ite_eq_left ht
  have hr (ω) : Y ω (r ω) = peeled P M r p X ω := (he' ω _ le_rfl).trans (hZ.start ω)
  have h0 (ω) : Y ω (σ ω) = X ω (σ ω) := by
    rcases (c.le ω).lt_or_eq with hlt|heq
    · exact (he ω ⟨le_rfl,hlt⟩).symm
    rw [heq,hr,peeled,hz ω heq,raise_zero P hM,sub_self,sub_zero]
  have hspan (ω) := (ht ω).trans (add_le_add_left (hs ω) T)
  have hh : After P N σ T M (fun ω => X ω (σ ω)) Y := by
    refine ⟨hy.adapted,hy.paths,h0,pre_predictable hy.adapted hy.paths,?_⟩
    intro i
    obtain ⟨I,hi,ha,hc⟩ := future_exists hσ N P T hM i hy
    obtain ⟨J,hj,_,_,heq⟩ := hZ.equation i
    refine ⟨I,hi,ha,hc,?_⟩
    filter_upwards [peeled_equation h c hM hs ht hy he hr i hi,heq,increment_agree hi hj]
      with ω h1 h2 h3 t hu
    let V := fun w => drift P (compensation α M) (Y ω w) i
    have hd : IntegrableOn V (Ioc (σ ω) t) clock :=
      (drift_int P _ t i (hy.paths ω)).mono_set (Ioc_subset_Ioc bot_le le_rfl)
    refine ⟨hd,?_⟩
    rcases le_or_gt t (r ω) with hv|hv
    · exact h1 t ⟨hu.1,hv⟩
    have h4 := h1 _ ⟨c.le ω,le_rfl⟩
    have hT := hu.2.trans (add_le_add_left (c.le ω) T)
    have h5 := (h2 t ⟨hv.le,hT⟩).2
    have h6 := h3 _ _ hv.le (by
      intro q hq
      have hp := pre_piece (hy.paths ω) (hZ.paths ω)
        (show EqOn (Y ω) (Z ω) (Ico (r ω) t) from fun _ h => he' _ _ h.1) hq
      simp [futureField,noise,hq.1,hq.2.trans hT,(c.le ω).trans_lt hq.1,hq.2.trans hu.2,hp])
    have h7 : (∫ w in Ioc (r ω) t, drift P (compensation α M) (Z ω w) i ∂clock) =
        ∫ w in Ioc (r ω) t, V w ∂clock :=
      setIntegral_congr_fun measurableSet_Ioc (fun w hw => by unfold V; rw [he' ω w hw.1.le])
    have h8 := setIntegral_union (f := V) (μ := clock)
      (Ioc_disjoint_Ioc_of_le (le_refl (r ω))) measurableSet_Ioc
      (hd.mono_set (Ioc_subset_Ioc le_rfl hv.le)) (hd.mono_set (Ioc_subset_Ioc (c.le ω) le_rfl))
    rw [Ioc_union_Ioc_eq_Ioc (c.le ω) hv.le] at h8
    rw [hr] at h4
    rw [he' ω t hv.le]
    unfold V at h7 h8
    linarith only [h4,h5,h6,h7,h8]
  refine ⟨Y,hh,he,?_⟩
  filter_upwards [after_quiet hh,c.one] with ω hq ho
  rcases ho.endpt with hp|⟨hs',heq,hν,j,hj⟩
  · rw [nextStart,hr,peeled,hp,raise_zero P hM,raise_zero P hM,sub_self,sub_zero]
  have hu := hq (p ω) (hν ▸ one_ne_zero) hj.2 (by rw [heq]; exact ⟨hs',hspan ω⟩)
  have hv := pre_piece (h.paths ω) (hy.paths ω) (he ω) (show r ω ∈ Ioc (σ ω) (r ω)
    from ⟨hs',le_rfl⟩)
  rw [heq] at hu
  have hw := hr ω
  rw [peeled,hv,hu] at hw
  unfold nextStart
  exact (eq_sub_iff_add_eq.mp hw).symm.trans (by abel)



/-- Ordered comparison for arbitrary solutions of the *untruncated*
equation. Neither solution is required to have been interlaced. -/
theorem full_order_schedule [F.IsComplete μ] [F.IsRightContinuous]
    (S : Schedule P N M τ T) (hM : 0 < M)
    (hx : FullAfter P N τ T a X) (hy : FullAfter P N τ T b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  have step (n : ℕ) : ∀ᵐ ω ∂μ, X ω (S.time n ω) ≤ Y ω (S.time n ω) →
      ∀ t ∈ Icc (S.time n ω) (S.time (n+1) ω),
        X ω t ≤ Y ω t ∧ (0 ≤ X ω (S.time n ω) → 0 ≤ X ω t) := by
    obtain ⟨U,hu,bu,eu⟩ := cap_extension hx (S.step n) hM (schedule_stop S n) (schedule_ge S n)
      (S.bound _) (S.idle _)
    obtain ⟨V,hv,bv,ev⟩ := cap_extension hy (S.step n) hM (schedule_stop S n) (schedule_ge S n)
      (S.bound _) (S.idle _)
    filter_upwards [eu,ev,after_order (schedule_stop S n) hM hu hv] with ω he hf ho hab t ht
    have hh := ho hab t ⟨ht.1,ht.2.trans (schedule_span S n ω)⟩
    rcases ht.2.lt_or_eq with hlt|heq
    · rw [bu ω (show t ∈ Ico (S.time n ω) (S.time (n+1) ω) from ⟨ht.1,hlt⟩),
        bv ω (show t ∈ Ico (S.time n ω) (S.time (n+1) ω) from ⟨ht.1,hlt⟩)]
      exact hh
    subst t
    rw [he,hf]
    refine ⟨raise_mono P hM _ hh.1,fun h => ?_⟩
    have hz := raise_mono P hM (S.point n ω) (hh.2 h)
    have h0 : raiseAt P M (S.point n ω) 0 = 0 := by funext i; simp [raiseAt,P.zero]
    rwa [h0] at hz
  filter_upwards [ae_all_iff.mpr step] with ω hw hab
  have aux (n : ℕ) : ∀ t ∈ Icc (τ ω) (S.time n ω),
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
    induction n with
    | zero =>
      intro t ht
      rw [S.initial] at ht
      rw [ht.2.antisymm ht.1,hx.start,hy.start]
      exact ⟨hab,id⟩
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (S.time n ω) with he|he
      · exact ih _ ⟨ht.1,he⟩
      have h := ih _ ⟨schedule_ge S n ω,le_rfl⟩
      have hh := hw n h.1 t ⟨he.le,ht.2⟩
      exact ⟨hh.1,hh.2 ∘ h.2⟩
  obtain ⟨n,hn⟩ := S.done ω
  simpa only [hn] using aux n

theorem full_order [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (H : Observations N)
    (hx : FullAfter P N τ T a X) (hy : FullAfter P N τ T b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ∈ Icc (τ ω) (τ ω+T),
      X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) :=
  full_order_schedule (actualSchedule hτ H P one_pos T) one_pos hx hy

theorem full_unique [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (H : Observations N)
    (hx : FullAfter P N τ T a X) (hy : FullAfter P N τ T a Y) :
    ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Icc (τ ω) (τ ω+T)) := by
  filter_upwards [full_order hτ H hx hy,full_order hτ H hy hx] with ω hu hv t ht
  exact le_antisymm (hu le_rfl t ht).1 (hv le_rfl t ht).1

lemma full_restrict [F.IsComplete μ] {U : ℝ≥0} (hx : FullAfter P N τ T a X)
    (hs : ∀ ω, τ ω ≤ σ ω) (ht : ∀ ω, σ ω + U ≤ τ ω + T) :
    FullAfter P N σ U (fun ω => X ω (σ ω)) X := by
  refine ⟨hx.adapted,hx.paths,fun _ => rfl,hx.pred,?_⟩
  intro i
  obtain ⟨I,hi,ha,hc,_⟩ := hx.equation i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [heat_between hx i hi] with ω hw t h
  exact ⟨heat_int P i (hx.paths ω) _ _,hw _ _ (hs ω) h.1 (h.2.trans (ht ω))⟩

theorem full_restart [F.IsComplete μ] [F.IsRightContinuous] {U : ℝ≥0}
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (H : Observations N)
    (hx : FullAfter P N τ T a X) (hs : ∀ ω, τ ω ≤ σ ω) (ht : ∀ ω, σ ω + U ≤ τ ω + T) :
    ∃ Y, FullAfter P N σ U (fun ω => X ω (σ ω)) Y ∧
      ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Icc (σ ω) (σ ω+U)) := by
  have ha := sample_vector hσ hx.adapted hx.paths
  obtain ⟨Y,_,hy,_⟩ := full_pair hσ H P U ha ha
  exact ⟨Y,hy,full_unique hσ H (full_restrict hx hs ht) hy⟩


end Unified.Theory11

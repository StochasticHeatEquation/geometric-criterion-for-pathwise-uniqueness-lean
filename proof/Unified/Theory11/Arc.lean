import Unified.Theory11.Slab
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


lemma drift_split (P : Model D) (c : ℝ) (i : ↥D) (hx : IsCadlag x) (hy : IsCadlag y)
    (he : EqOn x y (Ico s t)) :
    (∫ v in Ioc s t, drift P c (x v) i ∂clock) =
      (∫ v in Ioc s t, heat P (y v) i ∂clock) -
        ∫ v in Ioc s t, c * amp P i y v ∂clock := by
  let := clock_null
  have hd := (drift_int P c t i hx).mono_set
    (Ioc_subset_Ioc (show 0 ≤ s from bot_le) le_rfl)
  have hh : IntegrableOn (fun v => heat P (y v) i) (Ioc s t) clock := by
    simpa [drift] using (drift_int P 0 t i hy).mono_set
      (Ioc_subset_Ioc (show 0 ≤ s from bot_le) le_rfl)
  have eq : (fun v => c * amp P i y v) =ᵐ[clock.restrict (Ioc s t)]
      (fun v => heat P (y v) i - drift P c (x v) i) := by
    filter_upwards [ae_restrict_of_ae (clock_pre hy),
      ae_restrict_mem (μ := clock) (measurableSet_Ioc (a := s) (b := t)),
      ae_restrict_of_ae (Ioo_ae_eq_Ioc (μ := clock) (a := s) (b := t)).symm] with v hv h h'
    have hv' : v ∈ Ioo s t := h'.mp h
    have he' : x v = y v := he ⟨hv'.1.le,hv'.2⟩
    unfold amp drift
    rw [hv,he']
    ring
  rw [integral_congr_ae eq,integral_sub hh hd]
  ring

omit m in
lemma local_capped (P : Model D) (M : ℝ) (i : ↥D)
    {ω : Ω} (hx : IsCadlag (X ω)) (hy : IsCadlag (Y ω))
    (he : EqOn (X ω) (Y ω) (Ico (τ ω) t)) (ht : t ≤ τ ω + T)
    (q : Point) (hq : q.1 ∈ Ioc (τ ω) t) :
    futureField P τ T M i X (ω,q) = capped P M i Y (ω,q) := by
  have hz := pre_piece hx hy he hq
  have h0 : 0 < q.1 := lt_of_le_of_lt bot_le hq.1
  simp [futureField,noise,capped,amp,hq.1,hq.2.trans ht,h0,hz]

variable {p : Ω → Point}

/-- On the entire first slab the increment of the original unbounded
integral gives the heat equation, including the possible terminal jump. -/
theorem slab_equation [F.IsComplete μ] [F.IsRightContinuous]
    (hM : 0 < M) (c : Cut P N M τ r p) (ht : ∀ ω, r ω ≤ τ ω + T)
    (hx : After P N τ T M a X) (hy : Regular F b Y)
    (hbefore : ∀ ω, EqOn (X ω) (Y ω) (Ico (τ ω) (r ω)))
    (hend : ∀ ω, Y ω (r ω) = nextStart P M r p X ω)
    (i : ↥D) (hi : Compensated N (whole P i Y) I) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (τ ω) (r ω),
      Y ω t i = a ω i + (∫ v in Ioc (τ ω) t, heat P (Y ω v) i ∂clock) + (I t ω - I (τ ω) ω) := by
  obtain ⟨L,hl,_,_,he⟩ := hx.equation i
  obtain ⟨K,J,hk,_,_,hj,hv⟩ := whole_integral hy N P hM i
  filter_upwards [he,hi.unique hk,hv,increment_agree hl hj,coarse_increment hy N P hM i,
    c.one,after_quiet hx] with ω ha hu hw hh hd ho hq t h
  have hT := h.2.trans (ht ω)
  have hb := (hbefore ω).mono (Ico_subset_Ico le_rfl h.2)
  have heq := hh _ _ h.1 (local_capped P M i (hx.paths ω) (hy.paths ω) hb hT)
  have hs := drift_split P (compensation α M) i (hx.paths ω) (hy.paths ω) hb
  have hx' := (ha _ ⟨h.1,hT⟩).2
  rw [hu,hu,hw,hw]
  rcases h.2.lt_or_eq with hlt|he'
  · have hc := hd _ _ h.1 0 (one_before ho hlt)
    rw [raise_zero P hM] at hc
    rw [← hbefore ω (show t ∈ Ico (τ ω) (r ω) from ⟨h.1,hlt⟩)]
    linarith only [hc,hs,hx',heq]
  subst t
  have hc := hd _ _ (c.le ω) _ ho
  rw [hend,nextStart]
  rcases ho.endpt with hz|⟨hr,hp,hν,j,hj'⟩
  · rw [hz,raise_zero P hM] at hc ⊢
    linarith only [hc,hs,hx',heq]
  · have hpre := hq (p ω) (hν ▸ one_ne_zero) hj'.2 (by rw [hp]; exact ⟨hr,ht ω⟩)
    rw [hp,pre_piece (hx.paths ω) (hy.paths ω) hb (show r ω ∈ Ioc (τ ω) (r ω) from
      ⟨hr,le_rfl⟩)] at hpre
    rw [hpre] at hc
    linarith only [hc,hs,hx',heq]


/-- A full, untruncated lattice equation in original time. The integrator
is evaluated by increments, never by restarting a copy in law. -/
structure FullAfter (P : Model D) (N : MarkedPRM α μ F) (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (a : Ω → State D) (X : Ω → Path D) : Prop where
  adapted : Adapted F (fun t ω => X ω t)
  paths : ∀ ω, IsCadlag (X ω)
  start : ∀ ω, X ω (τ ω) = a ω
  pred : Measurable[F.predictable] (fun p : ℝ≥0 × Ω => pre (X p.2) p.1)
  equation : ∀ i : ↥D, ∃ I, Compensated N (whole P i X) I ∧ Adapted F I ∧
    (∀ ω, IsCadlag (fun t => I t ω)) ∧
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (τ ω) (τ ω+T),
      IntegrableOn (fun v => heat P (X ω v) i) (Ioc (τ ω) t) clock ∧
      X ω t i = a ω i + (∫ v in Ioc (τ ω) t, heat P (X ω v) i ∂clock) + (I t ω - I (τ ω) ω)

lemma heat_int (P : Model D) (i : ↥D) (hx : IsCadlag x) (s t : ℝ≥0) :
    IntegrableOn (fun v => heat P (x v) i) (Ioc s t) clock := by
  simpa [drift] using (drift_int P 0 t i hx).mono_set
    (Ioc_subset_Ioc (show 0 ≤ s from bot_le) le_rfl)

variable {S : Schedule P N M τ T} (U : Stages S a)

theorem joined_equation [F.IsComplete μ] [F.IsRightContinuous] (hM : 0 < M) :
    FullAfter P N τ T a (joined U) := by
  obtain ⟨ha,hc⟩ := joined_regular U hM
  have hz (ω) : joined U ω (τ ω) = a ω := by
    simpa only [S.initial,U.start] using joined_edge U hM ω 0
  have hy : Regular F (fun ω => joined U ω 0) (joined U) := ⟨ha,hc,fun _ => rfl⟩
  refine ⟨ha,hc,hz,pre_predictable ha hc,?_⟩
  intro i
  obtain ⟨I,_,hi,hI,hcI,_⟩ := whole_integral hy N P hM i
  refine ⟨I,hi,hI,hcI,?_⟩
  have step (n) := slab_equation hM (S.step n) (schedule_span S n) (U.evolve n) hy
    (fun ω _ h => (joined_read U hM ω n h).symm)
    (fun ω => by rw [joined_edge U hM,U.advance]) i hi
  filter_upwards [ae_all_iff.mpr step] with ω hw t ht
  let H := fun v => heat P (joined U ω v) i
  have aux (n : ℕ) (h : t ∈ Icc (τ ω) (S.time n ω)) :
      joined U ω t i = a ω i + (∫ v in Ioc (τ ω) t, H v ∂clock) + (I t ω - I (τ ω) ω) := by
    clear ht
    induction n generalizing t with
    | zero =>
      rw [S.initial] at h
      rw [le_antisymm h.2 h.1,hz]
      simp
    | succ n ih =>
      rcases le_or_gt t (S.time n ω) with he|he
      · exact ih t ⟨h.1,he⟩
      have h0 := schedule_ge S n ω
      have h1 := ih _ ⟨h0,le_rfl⟩
      rw [joined_edge U hM] at h1
      have h2 := hw n t ⟨he.le,h.2⟩
      have hu := setIntegral_union (f := H) (μ := clock)
        (Ioc_disjoint_Ioc_of_le (le_refl (S.time n ω))) measurableSet_Ioc
        (heat_int P i (hc ω) (τ ω) (S.time n ω)) (heat_int P i (hc ω) (S.time n ω) t)
      rw [Ioc_union_Ioc_eq_Ioc h0 he.le] at hu
      unfold H at *
      linarith only [hu,h1,h2]
  obtain ⟨n,hn⟩ := S.done ω
  exact ⟨heat_int P i (hc ω) _ _,aux n (by rwa [hn])⟩

theorem interlace [F.IsComplete μ] [F.IsRightContinuous] (S : Schedule P N M τ T)
    (hM : 0 < M) (ha : Measurable[S.first.measurableSpace] a) :
    ∃ U : Stages S a, FullAfter P N τ T a (joined U) ∧
      ∀ V : Stages S a, ∀ᵐ ω ∂μ, EqOn (joined U ω) (joined V ω) (Icc (τ ω) (τ ω+T)) := by
  obtain ⟨U⟩ := stages_exist S hM ha
  exact ⟨U,joined_equation U hM,joined_unique U hM⟩


end Unified.Theory11

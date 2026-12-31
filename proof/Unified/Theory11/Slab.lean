import Unified.Theory11.Current
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


lemma slab_diff {ν : Measure Point} {A : Set Point} {H : Point → ℝ} (hA : MeasurableSet A)
    (hi : IntegrableOn H (A ∩ {p : Point | p.1 ≤ t}) ν) (hs : s ≤ t) :
    (∫ p in A ∩ {p : Point | p.1 ≤ t}, H p ∂ν) -
      (∫ p in A ∩ {p : Point | p.1 ≤ s}, H p ∂ν) =
    ∫ p in A ∩ {p : Point | p.1 ∈ Ioc s t}, H p ∂ν := by
  have he : A ∩ {p : Point | p.1 ≤ s} ∪ A ∩ {p : Point | p.1 ∈ Ioc s t} =
      A ∩ {p : Point | p.1 ≤ t} := by
    ext p
    simp only [mem_inter_iff,mem_union,mem_ofPred_eq,mem_Ioc]
    grind
  rw [← he] at hi ⊢
  have hd : Disjoint (A ∩ {p : Point | p.1 ≤ s}) (A ∩ {p : Point | p.1 ∈ Ioc s t}) :=
    Set.disjoint_left.mpr fun _ h k => k.2.1.not_ge h.2
  rw [setIntegral_union hd
    (hA.inter (measurable_fst measurableSet_Ioc)) (hi.mono_set subset_union_left)
    (hi.mono_set subset_union_right),add_sub_cancel_left]

lemma primitive_agree {ν : Measure Point} {H G : Point → ℝ} (hm : Measurable H)
    (hk : Measurable G) (n : ℕ) (hn : ν (exhaustion α n).carrier ≠ ∞)
    (hs : s ≤ t) (he : ∀ p : Point, p.1 ∈ Ioc s t → H p = G p) :
    primitive α ν H n t - primitive α ν H n s =
      primitive α ν G n t - primitive α ν G n s := by
  have h (ρ : Measure Point) (hρ : ρ (exhaustion α n).carrier ≠ ∞) :
      (∫ p in (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ t}, clipMark n (H p) ∂ρ) -
      (∫ p in (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ s}, clipMark n (H p) ∂ρ) =
      (∫ p in (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ t}, clipMark n (G p) ∂ρ) -
      (∫ p in (exhaustion α n).carrier ∩ {q : Point | q.1 ≤ s}, clipMark n (G p) ∂ρ) := by
    rw [slab_diff (exhaustion α n).measurable
        ((clipMark_integrable hρ hm n).mono_set inter_subset_left) hs,
      slab_diff (exhaustion α n).measurable
        ((clipMark_integrable hρ hk n).mono_set inter_subset_left) hs]
    exact setIntegral_congr_fun ((exhaustion α n).measurable.inter
      (measurable_fst measurableSet_Ioc)) fun p hp => congrArg _ (he p hp.2)
  unfold primitive
  linarith only [h ν hn,h (intensity α) (exhaustion α n).finite]

/-- Locality simultaneously for every pair of endpoints, including random ones. -/
theorem increment_agree [F.IsComplete μ] (hi : Compensated N g I) (hj : Compensated N f J) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, s ≤ t → (∀ p : Point, p.1 ∈ Ioc s t → g (ω,p) = f (ω,p)) →
      I t ω - I s ω = J t ω - J s ω := by
  have aux (T : ℕ) : ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (∀ p : Point, p.1 ∈ Ioc s t → g (ω,p) = f (ω,p)) → I t ω - I s ω = J t ω - J s ω := by
    obtain ⟨j,hj',hw⟩ := ucp_subsequence
      (f := fun n v ω => primitive α (N.N ω) (fun q => g (ω,q)) n v)
      (g := I) (T := T) (hi.isIntegral T)
    obtain ⟨k,hk',hv⟩ := ucp_subsequence
      (f := fun n v ω => primitive α (N.N ω) (fun q => f (ω,q)) (j n) v)
      (g := J) (T := T) (fun ε hε => (hj.isIntegral T ε hε).comp hj'.tendsto_atTop)
    filter_upwards [hw,hv,N.finite_on_exhaustion] with ω hw hv hn s t hs ht he
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    have hz : |I t ω - I s ω - (J t ω - J s ω)| ≤ 0 := by
      apply ge_of_tendsto (show Tendsto (fun n => 2*((1/2 : ℝ)^(k n)+(1/2 : ℝ)^n)) atTop (𝓝 0) by
        simpa using (((hp.comp hk'.tendsto_atTop).add hp).const_mul 2))
      filter_upwards [hk'.tendsto_atTop.eventually hw,hv] with n hw' hv'
      have hh := primitive_agree (H := fun p => g (ω,p)) (G := fun p => f (ω,p))
        (ν := N.N ω) (α := α) (hi.predictable.measurable.comp measurable_prodMk_left)
        (hj.predictable.measurable.comp measurable_prodMk_left) (j (k n)) (hn _).ne hs he
      apply abs_le.mpr
      constructor <;> linarith only [hh,abs_le.mp (hw' t ht),abs_le.mp (hw' s (hs.trans ht)),
        abs_le.mp (hv' t ht),abs_le.mp (hv' s (hs.trans ht))]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
  filter_upwards [ae_all_iff.mpr aux] with ω hw s t hs he
  obtain ⟨T,ht⟩ := exists_nat_ge t
  exact hw T s t hs ht he


lemma clock_null : NullSingletonClass clock := by
  constructor
  intro v
  have hm := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [clock,hm.comap_apply,image_singleton,measure_singleton]

/-- A jump of size bounded away from zero is isolated from the left
among jumps of that size. This is used only inside clock integrals. -/
lemma clock_pre (hx : IsCadlag x) : pre x =ᵐ[clock] x := by
  let A (k : ℕ) := {v : ℝ≥0 | 1 / ((k:ℝ)+1) ≤ dist (pre x v) (x v)}
  have hc (k) : (A k).Countable := by
    apply (countable_setOfPred_isolated_left_within (s := A k)).mono
    intro v hv
    refine ⟨hv,?_⟩
    have hh := hx.tendsto_nhdsLT_leftLim v
    have hm := ((continuousWithinAt_leftLim_Iic hh).tendsto.mono_left
      (nhdsWithin_mono v Iio_subset_Iic_self)).dist hh
    have he : ∀ᶠ r in 𝓝[<] v, r ∉ A k := by
      rw [dist_self] at hm
      exact (hm.eventually (gt_mem_nhds (show 0 < 1 / ((k:ℝ)+1) by positivity))).mono
        fun r hr => not_le.mpr hr
    rw [Set.inter_comm,nhdsWithin_inter']
    exact inf_principal_eq_bot.mpr he
  let := clock_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp ((countable_iUnion hc).measure_zero clock)]
    with v hv
  by_contra hn
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
  exact hv (mem_iUnion.mpr ⟨k,hk.le⟩)

lemma pre_piece (hx : IsCadlag x) (hy : IsCadlag y) (he : EqOn x y (Ico s t))
    (hu : u ∈ Ioc s t) : pre x u = pre y u := by
  have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨s,hu.1⟩
  apply tendsto_nhds_unique (hx.tendsto_nhdsLT_leftLim u)
  apply (hy.tendsto_nhdsLT_leftLim u).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with v hv hv'
  exact (he ⟨(show s < v from hv').le,(show v < u from hv).trans_le hu.2⟩).symm



lemma one_before {ν : Measure Point} {p : Point}
    (h : One P M ν s t p) (hu : u < t) : One P M ν s u 0 := by
  refine ⟨?_,Or.inl rfl⟩
  intro q hq hv i hi
  have he := h.unique q hq ⟨hv.1,hv.2.trans hu.le⟩ i hi
  rcases h.endpt with hz|⟨_,ht,_⟩
  · exact he.trans hz
  · exact ((hv.2.trans_lt hu).ne ((congrArg Prod.fst he).trans ht)).elim

omit m in
lemma one_sum {ν : Measure Point} {p : Point} (hM : 0 < M)
    (h : One P M ν s t p) (ha : ∀ᵐ q ∂ν, ν {q} ≠ 0) (i : ↥D) (ω : Ω) :
    (∫ q in {q : Point | q.1 ∈ Ioc s t}, coarse P M i X (ω,q) ∂ν) =
      raiseAt P M p (pre (X ω) t) i - pre (X ω) t i := by
  let A := {q : Point | q.1 ∈ Ioc s t}
  have hm : MeasurableSet A := measurable_fst measurableSet_Ioc
  let H := fun q => coarse P M i X (ω,q)
  have he : A.indicator H =ᵐ[ν] ({p} : Set Point).indicator (A.indicator H) := by
    filter_upwards [ha] with q hq
    by_cases hp : q = p
    · exact (indicator_of_mem (mem_singleton_iff.mpr hp) _).symm
    rw [indicator_of_notMem (mt mem_singleton_iff.mp hp)]
    by_cases hv : q ∈ A
    · have hn : ¬large P M i q := fun hi => hp (h.unique q hq hv i hi)
      rw [indicator_of_mem hv]
      exact ite_eq_right fun h => hn h.2
    exact indicator_of_notMem hv _
  rw [← integral_indicator hm,integral_congr_ae he,integral_indicator (measurableSet_singleton p),
    integral_singleton,smul_eq_mul]
  rcases h.endpt with hz|⟨hs,ht,hp,_⟩
  · subst p
    have hz : (0:Point) ∉ A := fun h => (not_lt_of_ge (show 0 ≤ s from bot_le)) h.1
    rw [indicator_of_notMem hz,mul_zero,raise_zero P hM,sub_self]
  have hv : p ∈ A := (show p.1 ∈ Ioc s t by rw [ht]; exact ⟨hs,le_rfl⟩)
  rw [indicator_of_mem hv,Measure.real,hp,ENNReal.toReal_one,one_mul]
  have hh : 0 < p.1 := lt_of_le_of_lt bot_le hv.1
  unfold H coarse raiseAt amp
  simp only [hh,true_and]
  rw [ht]
  split <;> ring

lemma coarse_increment (h : Regular F a X) (N : MarkedPRM α μ F)
    (P : Model D) (hM : 0 < M) (i : ↥D) :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, s ≤ t → ∀ p, One P M (N.N ω) s t p →
      N.value (coarse P M i X) t ω - N.value (coarse P M i X) s ω =
        (raiseAt P M p (pre (X ω) t) i - pre (X ω) t i) -
          ∫ v in Ioc s t, compensation α M * amp P i (X ω) v ∂clock := by
  have hv := coarse_local (μ := μ) (α := α) h P hM i
  filter_upwards [N.atomic_support,ae_all_iff.mpr fun k : ℕ =>
    N.integrable_N (coarse_pred h P M i) hv k] with ω ha hn s t hs p hp
  obtain ⟨k,hk⟩ := exists_nat_ge t
  have hi : IntegrableOn (fun q => coarse P M i X (ω,q)) (univ ∩ {q : Point | q.1 ≤ t})
      (N.N ω) := (hn k).mono_set (fun _ h => le_trans h.2 hk)
  have hr := slab_diff MeasurableSet.univ hi hs
  simp only [univ_inter] at hr
  rw [one_sum hM hp ha i ω] at hr
  have hx := (amp_int (show (0:ℝ) < 1 from one_pos) (show (1:ℝ) < 2 by norm_num) i
    (adapted_pred h.adapted h.paths P 1 2 0 t i) (h.paths ω)).const_mul (compensation α M)
  have hd := integral_diff hx hs le_rfl
  unfold MarkedPRM.value raw
  rw [(coarse_sections h P hM i α ω t).2,(coarse_sections h P hM i α ω s).2]
  linarith only [hr,hd]


end Unified.Theory11

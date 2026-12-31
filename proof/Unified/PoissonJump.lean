import Unified.PoissonVoid

/-! Pathwise jumps of finite-window compensated primitives. The signed
jump identity includes the full time fibre, so it does not require
simplicity of the point measure or uniqueness of a mark at a given time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Stable

def clipMark (n : ℕ) (z : ℝ) := max (-(n : ℝ)) (min (n : ℝ) z)

def primitive (a : Index) (N : Measure Point) (H : Point → ℝ) (n : ℕ) (t : ℝ≥0) :=
  (∫ q in (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ t}, clipMark n (H q) ∂N) -
  ∫ q in (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ t}, clipMark n (H q) ∂intensity a

variable {a : Index} {N : Measure Point} {H : Point → ℝ} {p : Point} {T : ℝ≥0}
    {B : ℝ} {n : ℕ}

theorem clipMark_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ clipMark n z :=
  le_max_of_le_right (le_min (Nat.cast_nonneg n) hz)

theorem clipMark_integrable {S : Set Point} (hN : N S ≠ ∞) (hm : Measurable H) (n : ℕ) :
    IntegrableOn (fun q ↦ clipMark n (H q)) S N := by
  have hi : IntegrableOn (fun _ ↦ (n : ℝ)) S N := integrableOn_const hN
  have hm' : Measurable (fun q ↦ clipMark n (H q)) := by unfold clipMark; fun_prop
  refine hi.mono' hm'.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩

theorem time_fibre_null (a : Index) (t : ℝ≥0) :
    intensity a {q : Point | q.1 = t} = 0 := by
  have h : ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)) {t} = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
      (by simp)
  rw [show {q : Point | q.1 = t} = {t} ×ˢ (univ : Set (ℝ × ℝ)) by ext; simp,
    intensity, Measure.prod_prod, h, zero_mul]

/-- Approach a cut from below. The strict cut is the left limit for every
integrable signed integrand, including at atoms of N. -/
theorem integral_before {S : Set Point} (hi : IntegrableOn H S N) (t : ℝ≥0) :
    Tendsto (fun r ↦ ∫ q in S ∩ {q : Point | q.1 ≤ r}, H q ∂N)
      (𝓝[<] t) (𝓝 (∫ q in S ∩ {q : Point | q.1 < t}, H q ∂N)) := by
  let f := fun r : ℝ≥0 ↦ {q : Point | q.1 ≤ r}.indicator H
  let g := {q : Point | q.1 < t}.indicator H
  have hm (r : ℝ≥0) : MeasurableSet {q : Point | q.1 ≤ r} :=
    measurableSet_le measurable_fst measurable_const
  have hg : MeasurableSet {q : Point | q.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  have he : Tendsto (fun r ↦ ∫ q in S, f r q ∂N)
      (𝓝[<] t) (𝓝 (∫ q in S, g q ∂N)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖H q‖)
      (.of_forall fun r ↦ (Integrable.indicator hi (hm r)).aestronglyMeasurable)
      (.of_forall fun r ↦ ae_of_all _ fun q ↦ ?_) hi.norm ?_
    · by_cases h : q.1 ≤ r <;> simp [f,h]
    · filter_upwards with q
      apply tendsto_const_nhds.congr'
      by_cases h : q.1 < t
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with r hr
        simp [f,g,h,le_of_lt hr]
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have h' : ¬ q.1 ≤ r := not_le.mpr ((show r < t from hr).trans_le (le_of_not_gt h))
        simp [f,g,h,h']
  simpa only [f,g,setIntegral_indicator (hm _),setIntegral_indicator hg] using he

theorem integral_fibre {S : Set Point} (hi : IntegrableOn H S N)
    (hs : MeasurableSet S) (t : ℝ≥0) :
    (∫ q in S ∩ {q : Point | q.1 ≤ t}, H q ∂N) =
      (∫ q in S ∩ {q : Point | q.1 < t}, H q ∂N) +
      ∫ q in S ∩ {q : Point | q.1 = t}, H q ∂N := by
  have he : S ∩ {q : Point | q.1 ≤ t} =
      (S ∩ {q : Point | q.1 < t}) ∪ (S ∩ {q : Point | q.1 = t}) := by
    ext q
    simp only [mem_inter_iff,mem_union,mem_ofPred_eq,le_iff_lt_or_eq,and_or_left]
  rw [he]
  refine setIntegral_union (Set.disjoint_left.mpr fun q hq hq' ↦ hq.2.ne hq'.2)
    (hs.inter (measurableSet_eq_fun measurable_fst measurable_const))
    (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left)

theorem primitive_jump (hN : N (exhaustion a n).carrier ≠ ∞) (hm : Measurable H) (t : ℝ≥0) :
    Tendsto (fun r ↦ primitive a N H n t - primitive a N H n r) (𝓝[<] t)
      (𝓝 (∫ q in (exhaustion a n).carrier ∩ {q : Point | q.1 = t}, clipMark n (H q) ∂N)) := by
  have hi := clipMark_integrable hN hm n
  have hν := clipMark_integrable (exhaustion a n).finite hm n
  have he := (tendsto_const_nhds (x := primitive a N H n t)).sub
    ((integral_before hi t).sub (integral_before hν t))
  have hz : intensity a ((exhaustion a n).carrier ∩ {q : Point | q.1 = t}) = 0 :=
    measure_mono_null inter_subset_right (time_fibre_null a t)
  refine he.trans_eq ?_
  unfold primitive
  rw [integral_fibre hi (exhaustion a n).measurable t,
    integral_fibre hν (exhaustion a n).measurable t, setIntegral_measure_zero _ hz]
  congr 1
  ring

theorem primitive_atom_le (hN : N (exhaustion a n).carrier ≠ ∞) (hp : 1 ≤ N {p})
    (hpn : p ∈ (exhaustion a n).carrier) (hm : Measurable H) (h0 : ∀ q, 0 ≤ H q)
    (ht : 0 < p.1) (hT : p.1 ≤ T) (hb : ∀ t ≤ T, |primitive a N H n t| ≤ B) :
    clipMark n (H p) ≤ 2 * B := by
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hfin := ne_top_of_le_ne_top hN (measure_mono (singleton_subset_iff.mpr hpn))
  have hreal : 1 ≤ N.real {p} := by simpa [measureReal_def] using ENNReal.toReal_mono hfin hp
  have hi := clipMark_integrable hN hm n
  have hu : (∫ q in {p}, clipMark n (H q) ∂N) ≤
      ∫ q in (exhaustion a n).carrier ∩ {q : Point | q.1 = p.1}, clipMark n (H q) ∂N := by
    refine setIntegral_mono_set (hi.mono_set inter_subset_left)
      (ae_of_all _ fun q ↦ clipMark_nonneg n (h0 q)) ?_
    filter_upwards with q hq
    have he : q = p := hq
    subst q
    exact ⟨hpn,rfl⟩
  rw [integral_singleton, smul_eq_mul] at hu
  refine ((le_mul_of_one_le_left (clipMark_nonneg n (h0 p)) hreal).trans hu).trans ?_
  apply le_of_tendsto (primitive_jump hN hm p.1)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt : r ≤ T := (show r < p.1 from hr).le.trans hT
  linarith [(abs_le.mp (hb _ hT)).2, (abs_le.mp (hb r hrt)).1]

theorem jump_bound (hN : ∀ n, N (exhaustion a n).carrier ≠ ∞) (hp : 1 ≤ N {p})
    (hm : Measurable H) (h0 : ∀ q, 0 ≤ H q) (ht : 0 < p.1) (hT : p.1 ≤ T)
    (hb : ∃ᶠ n in atTop, ∀ t ≤ T, |primitive a N H n t| ≤ B) : H p ≤ 2 * B := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := exists_nat_ge (H p)
  obtain ⟨n,hn,hnk,hnj⟩ :=
    (hb.and_eventually ((eventually_ge_atTop k).and (eventually_ge_atTop j))).exists
  have hu := primitive_atom_le (hN n) hp (monotone_spanningSets _ hnk hk) hm h0 ht hT hn
  exact (le_max_of_le_right (le_min (hj.trans (Nat.cast_le.mpr hnj)) le_rfl)).trans hu

end Unified.Stable

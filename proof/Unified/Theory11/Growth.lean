import Unified.Theory11.Reader

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

open ProbabilityTheory

lemma segment_growth {c u v r : ℝ} {f : ℝ → State D} {K : ℝ≥0}
    (hk : LipschitzWith K (drift P c)) (hf : Segment P c u v f)
    (hu : 0 ≤ u) (hv : v ≤ T) (hr : r ∈ Icc u v) :
    ‖f r‖ ≤ ‖f u‖ * Real.exp (K * T) := by
  have h0 : Segment P c u v (fun _ => 0) := by
    intro w _ i
    rw [show drift P c 0 i = 0 by simp [drift,heat,ext0,P.zero]]
    exact hasDerivWithinAt_const _ _ _
  have he := dist_le_of_trajectories_ODE (v := fun _ => drift P c)
    (fun _ => hk) (segment_continuous hf) (segment_right hf)
    (segment_continuous h0) (segment_right h0) le_rfl _ hr
  simp only [dist_zero_right] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith [hr.2]) K.val_nonneg)) (norm_nonneg _))

lemma amp_le {B : ℝ≥0} (hb : LipschitzWith B P.b) (i : ↥D) (b : State D) :
    ‖P.e i * P.b (b i)‖ ≤ (B:ℝ) * ‖b‖ := by
  have hd := hb.dist_le_mul (b i) 0
  rw [P.zero,dist_zero_right,dist_zero_right] at hd
  rcases P.binary i with he | he
  · rw [he,zero_mul,norm_zero]
    positivity
  · rw [he,one_mul]
    exact hd.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm b i) B.val_nonneg)

lemma jump_growth {B : ℝ≥0} (hb : LipschitzWith B P.b) (v : Mark D)
    (hv : v.z ≤ M) (b : State D) :
    ‖jump P v b‖ ≤ ‖b‖ * (1 + M * B / P.l) := by
  have hm := v.pos.trans_le hv
  have hl := P.hl
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mul_add,mul_one]
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_le_pi_norm b i)
  split
  · rw [mul_assoc,norm_div,norm_mul,Real.norm_eq_abs v.z,abs_of_pos v.pos,
      Real.norm_eq_abs P.l,abs_of_pos hl]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hv (amp_le hb i b) (norm_nonneg _) hm.le) hl.le).trans_eq (by ring)
  · rw [norm_zero]
    positivity

lemma path_growth {c : ℝ} {K B : ℝ≥0} {b : State D} {f : ℝ → State D}
    (hk : LipschitzWith K (drift P c)) (hb : LipschitzWith B P.b) (hm : 0 < M)
    (hr : Recorded P ε M T s S ms) (hf : Follows P c T f ms s b) :
    ∀ r ∈ Icc (s:ℝ) T, ‖f r‖ ≤ ‖b‖ * Real.exp (K * T) *
      ((1 + M * B / P.l) * Real.exp (K * T)) ^ S.card := by
  let E := Real.exp ((K:ℝ) * T)
  let J := 1 + M * B / P.l
  have hl := P.hl
  have hj : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have hje := one_le_mul_of_one_le_of_one_le hj he
  induction hr generalizing b with
  | @nil s hs =>
    intro r h
    rw [Follows] at hf
    simpa [hf.2.1] using segment_growth (T := T) hk hf.2.2 s.val_nonneg le_rfl h
  | @cons s S q i ms hq hq' hz hs ht tail ih =>
    intro r h
    rw [Follows] at hf
    obtain ⟨_,g,hg,hd,hpre,htail⟩ := hf
    have hseg := fun v hv => segment_growth (T := T) hk hd s.val_nonneg hq'.1.2 (r := v) hv
    rw [← Finset.card_erase_add_one hq,pow_succ]
    by_cases hlt : r < (q.1:ℝ)
    · rw [hpre _ ⟨h.1,hlt⟩,← hg]
      exact (hseg r ⟨h.1,hlt.le⟩).trans (le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hje) hje))
    · have h1 := ih htail r ⟨not_lt.mp hlt,h.2⟩
      have h2 := jump_growth hb (actualMark i q hz) hq'.2.2.2 (g q.1)
      have h3 := hseg q.1 ⟨hs.le,le_rfl⟩
      rw [hg] at h3
      refine h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3
          (show 0 ≤ J from zero_le_one.trans hj))) (Real.exp_pos _).le)
        (pow_nonneg (zero_le_one.trans hje) _)).trans_eq ?_)
      unfold J E
      ring

def domainWindow (P : Model D) (α : Index) (T : ℝ≥0) (M : ℝ) (hε : 0 < ε) : Window α where
  carrier := ⋃ i, box P T ε M i
  measurable := MeasurableSet.iUnion fun i => (cellWindow P α T M i hε).measurable
  finite := ne_of_lt ((measure_iUnion_fintype_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (cellWindow P α T M i hε).finite))

lemma sample_card (hε : 0 < ε) (h : Sample P T ε M ν S) (α : Index) :
    (S.card : ℝ≥0∞) ≤ ν (domainWindow P α T M hε).carrier := by
  have hd : PairwiseDisjoint (↑S) (fun q => ({q} : Set Point)) :=
    fun _ _ _ _ h => disjoint_singleton.mpr h
  calc
    _ = ∑ _q ∈ S, (1 : ℝ≥0∞) := by simp
    _ = ∑ q ∈ S, ν {q} := Finset.sum_congr rfl (fun q hq => (h.unit q hq).symm)
    _ ≤ _ := by
      rw [← measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
      apply measure_mono
      exact iUnion₂_subset fun q hq => singleton_subset_iff.mpr
        (mem_iUnion.mpr ((h.exact_mem q).mp hq).2)

lemma count_power (N : MarkedPRM α μ F) (W : Window α) (b : ℝ) :
    Integrable (fun ω => b ^ N.count W ω) μ := by
  have h : Integrable (fun k : ℕ => b ^ k) (μ.map (N.count W)) := by
    rw [N.law W,integrable_poissonMeasure_iff]
    let r := (intensity α W.carrier).toNNReal
    convert (Real.summable_pow_div_factorial ((r:ℝ)*‖b‖)).mul_left (Real.exp (-r)) using 1
    funext k
    rw [mul_pow,norm_pow]
    unfold r
    ring
  exact h.comp_measurable (N.measurable W)


theorem driven_budget (h : Driven P N ε M T a X) (hε : 0 < ε) (hM : ε < M)
    (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ᵐ ω ∂μ, ∀ u ≤ T, ‖X ω u‖ ^ 2 ≤ G ω := by
  obtain ⟨K,hk⟩ := drift_lipschitz P (compensation α ε)
  obtain ⟨B,hb⟩ := P.lip
  let W := domainWindow P α T M hε
  let E := Real.exp ((K:ℝ) * T)
  let J := (1 + M * B / P.l) * E
  have hm := hε.trans hM
  have hl := P.hl
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have hj : 1 ≤ J :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) he
  have hw (q) (hq : q ∈ W.carrier) : 0 < q.1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact hi.1.1
  have h0 : Measurable[F 0] a := by
    have heq : (fun ω => X ω 0) = a := funext h.starts
    rw [← heq]
    exact h.adapted 0
  have hi : IndepFun a (N.count W) μ :=
    indep_of_indep_of_le (N.future 0) h0.comap_le
      (le_iSup (fun A : {A : Window α // ∀ p ∈ A.carrier, 0 < p.1} =>
        MeasurableSpace.comap (N.count A.val) inferInstance) ⟨W,hw⟩)
  have hij := hi.comp (show Measurable (fun b : State D => (‖b‖ * E)^2) by fun_prop)
    (show Measurable (fun n : ℕ => (J ^ 2)^n) from .of_discrete)
  have hg : Integrable (fun ω => (‖a ω‖ * E)^2) μ := by
    simp only [mul_pow]
    exact ha.mul_const _
  refine ⟨fun ω => (‖a ω‖ * E)^2 * (J ^ 2)^N.count W ω,
    hij.integrable_mul hg (count_power N W (J ^ 2)),?_⟩
  filter_upwards [h.follows,N.version W] with ω hw hc u hu
  have hω : ‖a ω‖ ≤ ‖a ω‖ := le_rfl
  obtain ⟨S,l,hs,hr,hf⟩ := hw
  have hcard : S.card ≤ N.count W ω := by
    exact_mod_cast ((sample_card hε hs α).trans_eq hc)
  have hx := path_growth hk hb hm hr hf u ⟨u.val_nonneg,hu⟩
  simp only [realPath,Real.toNNReal_coe] at hx
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hx.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hω (zero_le_one.trans he))
      (pow_le_pow_right₀ hj hcard) (pow_nonneg (zero_le_one.trans hj) _)
      (mul_nonneg ((norm_nonneg _).trans hω) (zero_le_one.trans he)))) 2
  rw [mul_pow,← pow_mul,Nat.mul_comm, pow_mul] at hp
  exact hp

omit m in
lemma field_square_le {B : ℝ≥0} (hb : LipschitzWith B P.b) (hε : 0 < ε)
    (hM : ε < M) (ht : t ≤ T) (i : ↥D) {ω : Ω} (hc : IsCadlag (X ω))
    {G : ℝ} (hp : ∀ u ≤ T, ‖X ω u‖^2 ≤ G) (q : Point) :
    (field P s t ε M i X (ω,q)) ^ 2 ≤
    G * (box P T ε M i).indicator (fun _ => ((B:ℝ) * M / P.l)^2) q := by
  have hg := (sq_nonneg _).trans (hp 0 bot_le)
  unfold field noise
  split
  · next h =>
    have hu : 0 < q.1 := lt_of_le_of_lt bot_le h.1.1
    have hv : q.1 ≤ T := h.1.2.trans ht
    have : NeBot (𝓝[<] q.1) := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
    have hw : ‖pre (X ω) q.1‖^2 ≤ G := by
      apply le_of_tendsto ((hc.tendsto_nhdsLT_leftLim q.1).norm.pow 2)
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hp u ((show u < q.1 from hu).le.trans hv)
    rw [indicator_of_mem (show q ∈ box P T ε M i from ⟨⟨hu,hv⟩,h.2⟩)]
    have hi := amp_le hb i (pre (X ω) q.1)
    have hz := hε.trans h.2.2.1
    have hm := hε.trans hM
    have hl := P.hl
    have h1 := div_le_div_of_nonneg_right (mul_le_mul hi h.2.2.2 hz.le
      (by positivity)) hl.le
    rw [Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow,mul_pow, sq_abs] at h2
    rw [div_pow,mul_pow]
    exact h2.trans (le_trans (le_of_eq (by ring :
      ((B:ℝ) * ‖pre (X ω) q.1‖ * M / P.l)^2 =
        ‖pre (X ω) q.1‖^2 * ((B:ℝ) * M / P.l)^2))
      (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hg (indicator_nonneg (fun _ _ => sq_nonneg _) _)

omit [IsProbabilityMeasure μ] in
theorem budget_mem (hε : 0 < ε) (hM : ε < M) (ht : t ≤ T) (i : ↥D)
    (hc : ∀ ω, IsCadlag (X ω)) (hm : Measurable (field P s t ε M i X))
    {G : Ω → ℝ} (hG : Integrable G μ) (hp : ∀ᵐ ω ∂μ, ∀ u ≤ T, ‖X ω u‖^2 ≤ G ω) :
    MemLp (field P s t ε M i X) 2 (μ.prod (intensity α)) := by
  obtain ⟨B,hb⟩ := P.lip
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  let W := cellWindow P α T M i hε
  have hi : Integrable (W.carrier.indicator (fun _ => ((B:ℝ) * M / P.l)^2)) (intensity α) :=
    (integrable_indicator_iff W.measurable).mpr (integrableOn_const W.finite)
  apply (hG.mul_prod hi).mono' ((hm.pow_const 2).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p hw
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact field_square_le hb hε hM ht i (hc p.1) hw p.2


theorem driven_mem (h : Driven P N ε M T a X) (hε : 0 < ε) (hM : ε < M)
    (ha : Integrable (fun ω => ‖a ω‖ ^ 2) μ) (s : ℝ≥0) (ht : t ≤ T) (i : ↥D) :
    MemLp (field P s t ε M i X) 2 (μ.prod (intensity α)) := by
  obtain ⟨G,hG,hp⟩ := driven_budget h hε hM ha
  exact budget_mem hε hM ht i h.paths (driven_pred h s t i).measurable hG hp

end Unified.Theory11

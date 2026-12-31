import Unified.MildSpaceTime
import L08Compact.SignedSourceInput14
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X Y : Paths.Process Ω} {J : Test → Ω → ℝ}

/-- Bounded-test continuity and linearity, without imposing an unsigned
weak equation on either of the finite-measure paths. -/
structure Linear (P : Measure Ω) (J : Test → Ω → ℝ) : Prop where
  zero : J 0 =ᵐ[P] 0
  add : ∀ {f g}, Good f → Good g → J (f + g) =ᵐ[P] J f + J g
  limit : ∀ {f : ℕ → Test} {g : Test} {B : ℝ}, (∀ n, Measurable (f n)) →
    (∀ n z, ‖f n z‖ ≤ B) → Good g →
    (∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
    TendstoInMeasure P (fun n => J (f n)) atTop (J g)

/-- Source term is included in the deterministic-test operator. Neither X
nor Y is assumed individually to solve a homogeneous stochastic equation. -/
structure SignedOperator (P : Measure Ω) (X Y : Paths.Process Ω) (T : ℝ≥0)
    (J : Test → Ω → ℝ) extends Linear P J : Prop where
  weak : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T → ∀ {f}, IsTest f →
    ∀ᵐ ω ∂P, IntegrableOn (drift X f ω) (Ioc (s:ℝ) (t:ℝ)) volume ∧
      IntegrableOn (drift Y f ω) (Ioc (s:ℝ) (t:ℝ)) volume ∧
      pair (X t ω) f - pair (Y t ω) f =
        pair (X s ω) f - pair (Y s ω) f +
        1/2 * ((∫ r in Ioc (s:ℝ) (t:ℝ), drift X f ω r) -
          (∫ r in Ioc (s:ℝ) (t:ℝ), drift Y f ω r)) + J (block s t f) ω

theorem Linear.limit_ae (op : Linear P J)
    {f : ℕ → Test} {g : Test} {B : ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n z, ‖f n z‖ ≤ B)
    (hg : Good g) (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => J (f n) ω) atTop (𝓝 (Y ω))) :
    J g =ᵐ[P] Y := by
  obtain ⟨u,hu,he⟩ := (op.limit hm hb hg ht).exists_seq_tendsto_ae
  filter_upwards [he,hy] with ω hω hω'
  exact tendsto_nhds_unique hω (hω'.comp hu.tendsto_atTop)

private theorem mul_nat (op : Linear P J) (n : ℕ) {f : Test} (hf : Good f) :
    J (fun z => f z * n) =ᵐ[P] fun ω => J f ω * n := by
  induction n with
  | zero => simp; exact op.zero
  | succ n ih =>
    have he : (fun z => f z * (↑(n+1:ℕ) : ℝ)) = (fun z => f z * n) + f := by
      ext; simp [mul_add]
    rw [he]
    filter_upwards [op.add (hf.mul_const n) hf, ih] with ω hω ihω
    simp only [Pi.add_apply] at hω
    rw [hω, ihω, Nat.cast_succ, mul_add, mul_one]

private theorem mul_int (op : Linear P J) (i : ℤ) {f : Test} (hf : Good f) :
    J (fun z => f z * i) =ᵐ[P] fun ω => J f ω * i := by
  cases i with
  | ofNat n => simpa using mul_nat op n hf
  | negSucc n =>
    have h := op.add (hf.mul_const (Int.negSucc n)) (hf.mul_const (n+1:ℕ))
    have he : (fun z => f z * (Int.negSucc n:ℝ)) + (fun z => f z * (↑(n+1:ℕ) : ℝ)) = 0 := by
      ext; simp; ring
    rw [he] at h
    filter_upwards [h,op.zero,mul_nat op (n+1) hf] with ω hω hz hn
    simp only [Pi.add_apply,hz,Pi.zero_apply,hn] at hω
    rw [eq_neg_of_add_eq_zero_left hω.symm]
    simp; ring

private theorem mul_rat (op : Linear P J) (q : ℚ) {f : Test} (hf : Good f) :
    J (fun z => f z * q) =ᵐ[P] fun ω => J f ω * q := by
  have h := mul_nat op q.den (hf.mul_const q)
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (fun z => f z * (q:ℝ) * q.den) = (fun z => f z * q.num) := by
    ext
    rw [Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hd]
  rw [he] at h
  filter_upwards [h,mul_int op q.num hf] with ω hω hn
  apply mul_right_cancel₀ hd
  rw [← hω,hn,Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hd]

theorem Linear.mul (op : Linear P J) (c : ℝ) {f : Test} (hf : Good f) :
    J (fun z => f z * c) =ᵐ[P] fun ω => J f ω * c := by
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto c
  obtain ⟨A,hA⟩ := hq.norm.bddAbove_range
  obtain ⟨B,hB⟩ := hf.2
  refine op.limit_ae (f := fun n z => f z * q n) (B := B*A)
    (fun n => (hf.mul_const _).1) (fun n z => ?_) (hf.mul_const c)
    (fun z => hq.const_mul _) ?_
  · rw [norm_mul]
    exact mul_le_mul (hB _) (hA ⟨n,rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hB z))
  · filter_upwards [ae_all_iff.mpr (fun n => mul_rat op (q n) hf)] with ω hω
    exact (hq.const_mul (J f ω)).congr' (Eventually.of_forall fun n => (hω n).symm)

variable {K : ℝ → Test} {M : ℝ → Ω → ℝ} {C : ℝ}
    {ν : Measure ℝ} {f : ℝ → ℝ}

private theorem sum_mul (op : Linear P J) (hk : ∀ y, Good (K y))
    (hm : ∀ y, M y =ᵐ[P] J (K y)) (s : Finset ℝ) (w : ℝ → ℝ) :
    Good (fun z => ∑ y ∈ s, K y z * w y) ∧
    J (fun z => ∑ y ∈ s, K y z * w y) =ᵐ[P] fun ω => ∑ y ∈ s, M y ω * w y := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨measurable_const,0,fun _ => norm_zero.le⟩,op.zero⟩
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hg := (hk x).mul_const (w x)
    refine ⟨hg.add ih.1, ?_⟩
    filter_upwards [op.add hg ih.1,op.mul (w x) (hk x),ih.2,hm x] with ω hω hmω hi he
    simp only [Pi.add_apply] at hω
    exact hω.trans (by rw [hmω,hi,he])

private theorem finite_weight (hf : Integrable f ν) (q : SimpleFunc ℝ ℝ) (g : ℝ → ℝ) :
    (∫ y, g (q y) * f y ∂ν) =
      ∑ x ∈ q.range, g x * ∫ y in q ⁻¹' {x}, f y ∂ν := by
  let v (x : ℝ) (y : ℝ) := (q ⁻¹' {x}).indicator (fun a => g x * f a) y
  have he (y : ℝ) : g (q y) * f y = ∑ x ∈ q.range, v x y := by
    rw [Finset.sum_eq_single_of_mem (q y) (q.mem_range_self _)]
    · simp [v]
    · intro x _ hx
      simp [v,Ne.symm hx]
  simp_rw [he]
  rw [integral_finsetSum q.range (f := v)
    (fun x _ => (hf.const_mul _).indicator (q.measurableSet_fiber _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold v
  rw [integral_indicator (q.measurableSet_fiber _),integral_const_mul]

theorem Linear.finite_average (op : Linear P J) (hf : Integrable f ν)
    (hk : ∀ y, Good (K y)) (hm : ∀ y, M y =ᵐ[P] J (K y)) (q : SimpleFunc ℝ ℝ) :
    Good (fun z => ∫ y, K (q y) z * f y ∂ν) ∧
    J (fun z => ∫ y, K (q y) z * f y ∂ν) =ᵐ[P] fun ω => ∫ y, M (q y) ω * f y ∂ν := by
  have he (z) := finite_weight hf q (fun y => K y z)
  have he' (ω) := finite_weight hf q (fun y => M y ω)
  simp_rw [he,he']
  exact sum_mul op hk hm q.range _

private def grid (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

private theorem grid_limit (hf : Integrable f ν) {g : ℝ → ℝ}
    (hc : Continuous g) (hb : ∀ y, ‖g y‖ ≤ C) :
    Tendsto (fun n => ∫ y, g (grid n y) * f y ∂ν) atTop (𝓝 (∫ y, g y * f y ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => C * ‖f y‖)
    (fun n => (hc.measurable.comp (grid n).measurable).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (hf.norm.const_mul C) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  · have ht : Tendsto (fun n => grid n y) atTop (𝓝 y) :=
      SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0:ℝ))
        (subset_closure (mem_univ y))
    exact ((hc.tendsto y).comp ht).mul_const _

theorem Linear.average (op : Linear P J) (hf : Integrable f ν)
    (hk : ∀ y, Measurable (K y)) (hb : ∀ y z, ‖K y z‖ ≤ C)
    (hc : ∀ z, Continuous (fun y => K y z))
    (hm : ∀ y, M y =ᵐ[P] J (K y))
    (ha : ∀ᵐ ω ∂P, Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B) :
    J (fun z => ∫ y, K y z * f y ∂ν) =ᵐ[P] fun ω => ∫ y, M y ω * f y ∂ν := by
  have hq := fun n => op.finite_average hf (fun y => ⟨hk y,C,hb y⟩) hm (grid n)
  have ht := fun z => grid_limit hf (hc z) (fun y => hb y z)
  have hu (n : ℕ) (z : ℝ≥0 × ℝ) :
      ‖∫ y, K (grid n y) z * f y ∂ν‖ ≤ ∫ y, C * ‖f y‖ ∂ν := by
    refine norm_integral_le_of_norm_le (hf.norm.const_mul C) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  refine op.limit_ae (fun n => (hq n).1.1) hu ⟨?_,_,fun z =>
    le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩ ht ?_
  · exact measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht)
  · filter_upwards [ha,ae_all_iff.mpr (fun n => (hq n).2)] with ω hω he
    obtain ⟨hmc,B,hmb⟩ := hω
    exact (grid_limit hf hmc hmb).congr' (Eventually.of_forall fun n => (he n).symm)

theorem Linear.average_finite (op : Linear P J) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hk : ∀ y, Measurable (K y)) (hb : ∀ y z, ‖K y z‖ ≤ C)
    (hc : ∀ z, Continuous (fun y => K y z))
    (hm : ∀ y, M y =ᵐ[P] J (K y))
    (ha : ∀ᵐ ω ∂P, Continuous (fun y => M y ω) ∧ ∃ B : ℝ, ∀ y, ‖M y ω‖ ≤ B) :
    J (fun z => ∫ y, K y z ∂ν) =ᵐ[P] fun ω => ∫ y, M y ω ∂ν := by
  simpa only [mul_one] using op.average (integrable_const (μ := ν) (1:ℝ)) hk hb hc hm ha


/-- Approximate the remaining time from below, so sampled times approach from the right. -/
private def endpoint (T : ℝ≥0) (n : ℕ) : SimpleFunc ℝ ℝ :=
  (SimpleFunc.eapprox (fun s : ℝ => ENNReal.ofReal (T-s)) n).map
    (fun x => (T:ℝ) - x.toReal)

private theorem endpoint_right {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) (n : ℕ) :
    s ≤ endpoint T n s ∧ endpoint T n s ∈ Ioc (0:ℝ) T := by
  let u := fun t : ℝ => ENNReal.ofReal (T-t)
  have hu : Measurable u := by unfold u; fun_prop
  have hle : SimpleFunc.eapprox u n s ≤ u s := by
    simpa only [SimpleFunc.iSup_eapprox_apply hu] using
      (le_iSup (fun k => SimpleFunc.eapprox u k s) n)
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := T-s)) hle
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)] at ht
  have hr : s ≤ endpoint T n s := le_sub_comm.mpr ht
  exact ⟨hr,hs.1.trans_le hr,sub_le_self _ ENNReal.toReal_nonneg⟩

private theorem endpoint_limit {s : ℝ} (hs : s ∈ Ioc (0:ℝ) T) :
    Tendsto (fun n => endpoint T n s) atTop (𝓝[≥] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
    fun n => (endpoint_right hs n).1⟩
  have hu : Measurable (fun t : ℝ => ENNReal.ofReal (T-t)) := by fun_prop
  have ht := ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox hu s)).const_sub (T:ℝ)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2),sub_sub_cancel] at ht
  exact ht

private theorem endpoint_dct {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt g (Ici s) s)
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ‖g s‖ ≤ B) :
    IntegrableOn g (Ioc (0:ℝ) T) volume ∧
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) T, g (endpoint T n s)) atTop
      (𝓝 (∫ s in Ioc (0:ℝ) T, g s)) := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hi : Integrable (fun _ => B) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hm (n : ℕ) : AEStronglyMeasurable (fun s => g (endpoint T n s)) μ :=
    ((endpoint T n).map g).measurable.aestronglyMeasurable
  have ht : ∀ᵐ s ∂μ, Tendsto (fun n => g (endpoint T n s)) atTop (𝓝 (g s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hc s hs).tendsto.comp (endpoint_limit hs)
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hi (fun n => ?_) ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb s hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb _ (endpoint_right hs n).2

private theorem signed_integrableOn_of_right_bounded {g : ℝ → ℝ} {B : ℝ}
    (hc : ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt g (Ici s) s)
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ‖g s‖ ≤ B) : IntegrableOn g (Ioc (0:ℝ) T) volume :=
  (endpoint_dct hc hb).1

variable {K : ℝ → Test} {M : ℝ → Ω → ℝ} {C : ℝ}

private theorem endpoint_eq (T : ℝ≥0) (n : ℕ) {α : Type*} (G : ℝ → α → ℝ) (z : α) :
      (∫ s in Ioc (0:ℝ) T, (Ioc (0:ℝ) T).indicator G (endpoint T n s) z * 1) =
      ∫ s in Ioc (0:ℝ) T, G (endpoint T n s) z := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [indicator_of_mem (endpoint_right hs n).2, mul_one]

private theorem endpoint_average (op : Linear P J)
    (hk : ∀ s ∈ Ioc (0:ℝ) T, Measurable (K s))
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ∀ z, ‖K s z‖ ≤ C)
    (hm : ∀ s ∈ Ioc (0:ℝ) T, M s =ᵐ[P] J (K s)) (n : ℕ) :
    Good (fun z => ∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z) ∧
    J (fun z => ∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z) =ᵐ[P]
      fun ω => ∫ s in Ioc (0:ℝ) T, M (endpoint T n s) ω := by
  let A := Ioc (0:ℝ) T
  have hg (s : ℝ) : Good (A.indicator K s) := by
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs]
      exact ⟨hk s hs,C,hb s hs⟩
    · rw [indicator_of_notMem hs]
      exact ⟨measurable_const,0,fun _ => norm_zero.le⟩
  have he (s : ℝ) : A.indicator M s =ᵐ[P] J (A.indicator K s) := by
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs,indicator_of_mem hs]
      exact hm s hs
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
      exact op.zero.symm
  have hi : IntegrableOn (fun _ => (1:ℝ)) A volume := integrableOn_const measure_Ioc_lt_top.ne
  have h := op.finite_average hi hg he (endpoint T n)
  rw [← funext (endpoint_eq T n K), ← funext (endpoint_eq T n M)]
  exact h

theorem Linear.time_average (op : Linear P J)
    (hk : ∀ s ∈ Ioc (0:ℝ) T, Measurable (K s))
    (hb : ∀ s ∈ Ioc (0:ℝ) T, ∀ z, ‖K s z‖ ≤ C)
    (hc : ∀ z, ∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => K r z) (Ici s) s)
    (hm : ∀ s ∈ Ioc (0:ℝ) T, M s =ᵐ[P] J (K s))
    (ha : ∀ᵐ ω ∂P, (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun r => M r ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖M s ω‖ ≤ B) :
    Good (fun z => ∫ s in Ioc (0:ℝ) T, K s z) ∧
    J (fun z => ∫ s in Ioc (0:ℝ) T, K s z) =ᵐ[P] fun ω => ∫ s in Ioc (0:ℝ) T, M s ω := by
  have hq := endpoint_average op hk hb hm
  have ht := fun z => (endpoint_dct (hc z) (fun s hs => hb s hs z)).2
  have hi : IntegrableOn (fun _ => C) (Ioc (0:ℝ) T) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hu (n : ℕ) (z : ℝ≥0 × ℝ) :
      ‖∫ s in Ioc (0:ℝ) T, K (endpoint T n s) z‖ ≤ ∫ _ in Ioc (0:ℝ) T, C := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hb _ (endpoint_right hs n).2 z
  constructor
  · exact ⟨measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht),_,
      fun z => le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩
  refine op.limit_ae (fun n => (hq n).1.1) hu ⟨?_,_,fun z =>
    le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hu n z)⟩ ht ?_
  · exact measurable_of_tendsto_metrizable (fun n => (hq n).1.1) (tendsto_pi_nhds.mpr ht)
  · filter_upwards [ha,ae_all_iff.mpr (fun n => (hq n).2)] with ω hω he
    obtain ⟨hmc,B,hmb⟩ := hω
    exact (endpoint_dct hmc hmb).2.congr' (Eventually.of_forall fun n => (he n).symm)


end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.Linear.average
#print axioms DotCMCompact.SignedMild.Linear.time_average

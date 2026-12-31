import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Tail

variable {E : Type*} [NormedAddCommGroup E] 

/-- Uniform convergence on every compact time interval preserves càdlàg paths. -/
private theorem cadlag_of_uniform [CompleteSpace E] {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (hc : ∀ n, IsCadlag (f n)) (hu : ∀ T, TendstoUniformlyOn f g atTop (Iic T)) :
    IsCadlag g := by
  constructor
  · intro t
    have ht : Iic (t+1) ∈ 𝓝 t := Iic_mem_nhds (by simp)
    have h := (hu (t+1)).tendstoUniformlyOnFilter.mono_right
      (show 𝓝[>] t ≤ 𝓟 (Iic (t+1)) from nhdsWithin_le_nhds.trans (le_principal_iff.mpr ht))
    exact h.tendsto_of_eventually_tendsto (.of_forall fun n => (hc n).isRightContinuous t)
      ((hu t).tendsto_at (mem_Iic.mpr le_rfl))
  · intro t
    rcases eq_or_neBot (𝓝[<] t) with hzero|hne
    · exact ⟨0,by simp [hzero]⟩
    choose L hL using fun n => (hc n).tendsto_nhdsLT t
    have ht : Iic t ∈ 𝓝[<] t := mem_of_superset self_mem_nhdsWithin Iio_subset_Iic_self
    have hC : CauchySeq L := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hu t).uniformCauchySeqOn
        (ε/2) (half_pos hε)
      refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      apply le_of_tendsto ((hL m).dist (hL n))
      filter_upwards [ht] with x hx using (hN m hm n hn x hx).le
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hC
    have h := (hu t).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr ht)
    exact ⟨l,h.tendsto_of_eventually_tendsto (.of_forall hL) hl⟩

/-- Telescoping a dyadic bound on adjacent differences. -/
private theorem geometric_uniform {f : ℕ → ℝ≥0 → E}
    (h : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (n : ℝ≥0), dist (f n t) (f (n+1) t) ≤ (1/2:ℝ)^n)
    (T : ℝ≥0) : UniformCauchySeqOn f atTop (Iic T) := by
  obtain ⟨k,hk⟩ := exists_nat_gt T
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop k))
  obtain ⟨K,hK,hεK⟩ := ((eventually_ge_atTop N).and (hg.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/4)))).exists
  refine ⟨K,?_⟩
  have hb (n : ℕ) (hn : K ≤ n) (t : ℝ≥0) (ht : t ∈ Iic T) :
      dist (f K t) (f n t) ≤ 2 * ((1/2:ℝ)^K - (1/2:ℝ)^n) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hstep := hN n (hK.trans hn)
      have ht' : t ≤ (n:ℝ≥0) := (show t ≤ T from ht).trans
        (hk.le.trans (Nat.cast_le.mpr hstep.2))
      apply (dist_triangle _ (f n t) _).trans
      rw [pow_succ]
      linarith [hstep.1 t ht']
  intro m hm n hn t ht
  apply (dist_triangle _ (f K t) _).trans_lt
  rw [dist_comm (f m t)]
  linarith [hb m hm t ht, hb n hn t ht, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m,
    pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]


variable [InnerProductSpace ℝ E]
    {ι : Type*} {Ω : Type*}

private theorem read_sum (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    inner ℝ (b i) (∑ j ∈ s, x j • b j) = x i := by
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,inner_smul_right,real_inner_self_eq_norm_sq,
    b.orthonormal.1 i]
  · simp
  · intro j _ hj
    rw [inner_smul_right,b.orthonormal.2 hj.symm,mul_zero]

private theorem norm_sum (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : ι → ℝ) :
    ‖∑ j ∈ s, x j • b j‖^2 = ∑ j ∈ s, (x j)^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left,read_sum b s x hi,sq]

private theorem cadlag_sum (b : HilbertBasis ι ℝ E)
    (c : ι → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, IsCadlag (fun t => c i t ω)) (s : Finset ι) (ω : Ω) :
    IsCadlag (fun t => ∑ i ∈ s, c i t ω • b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsCadlag.const
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact ((hc i ω).continuous_comp (continuous_id.smul (continuous_const (y := b i)))).add ih

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m} [Countable ι]

private theorem exhaust (b : HilbertBasis ι ℝ E) (c : ι → ℝ≥0 → Ω → ℝ)
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ s : Finset ι, ∀ u : Finset ι, Disjoint s u →
        P {ω | ∃ t ≤ T, ε^2 < ∑ i ∈ u, (c i t ω)^2} ≤ δ) :
    ∃ S : ℕ → Finset ι, (∀ i, ∀ᶠ n in atTop, i ∈ S n) ∧
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, UniformCauchySeqOn
        (fun n t => ∑ i ∈ S n, c i t ω • b i) atTop (Iic T) := by
  classical
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  choose a ha using fun n : ℕ => h n ((1/2:ℝ)^n) (by positivity) ((2⁻¹:ℝ≥0∞)^n)
    (pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))))
  let S := fun n => (Finset.range (n+1)).biUnion (fun k => w k ∪ a k)
  have hm : Monotone S := fun _ _ hij => Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.range_mono (Nat.succ_le_succ hij))
  have hs (n : ℕ) : w n ∪ a n ⊆ S n :=
    Finset.subset_biUnion_of_mem (fun k => w k ∪ a k) (Finset.mem_range.mpr (by omega))
  refine ⟨S, fun i => ?_, ?_⟩
  · filter_upwards [hw.eventually (eventually_ge_atTop ({i} : Finset ι))] with n hn
    exact hs n (Finset.mem_union_left _ (hn (Finset.mem_singleton_self i)))
  let A (n : ℕ) := {ω | ∃ t ≤ (n:ℝ≥0),
    ((1/2:ℝ)^n)^2 < ∑ i ∈ S (n+1) \ S n, (c i t ω)^2}
  have hA (n : ℕ) : P (A n) ≤ (2⁻¹:ℝ≥0∞)^n := ha n _
    (Finset.disjoint_sdiff.mono_left (Finset.union_subset_iff.mp (hs n)).2)
  have hsum : (∑' n, P (A n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (f := fun n => P (A n)) (g := fun n => (2⁻¹:ℝ≥0∞)^n) hA)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem hsum] with ω hω T
  refine geometric_uniform ?_ T
  filter_upwards [hω] with n hn t ht
  rw [dist_comm,dist_eq_norm,← Finset.sum_sdiff_eq_sub (hm (Nat.le_succ n))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sum b _ (fun i => c i t ω)]
  exact le_of_not_gt fun h' => hn ⟨t,ht,h'⟩


variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Hilbert-valued reconstruction from scalar coordinates. A single full-probability
event identifies all coordinates simultaneously at every time. -/
theorem reconstruct [F.IsComplete P] (b : HilbertBasis ι ℝ E) (c : ι → ℝ≥0 → Ω → ℝ)
    (had : ∀ i, Adapted F (c i)) (hc : ∀ i ω, IsCadlag (fun t => c i t ω))
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ s : Finset ι, ∀ u : Finset ι, Disjoint s u →
        P {ω | ∃ t ≤ T, ε^2 < ∑ i ∈ u, (c i t ω)^2} ≤ δ) :
    ∃ M : ℝ≥0 → Ω → E, Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      (∀ᵐ ω ∂P, ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) ∧
      ((∀ i ω, Continuous (fun t => c i t ω)) → ∀ ω, Continuous (fun t => M t ω)) := by
  classical
  obtain ⟨S,hs,hg⟩ := exhaust b c h
  let U := fun n t ω => ∑ i ∈ S n, c i t ω • b i
  let G := {ω | ∀ T : ℝ≥0, UniformCauchySeqOn (fun n t => U n t ω) atTop (Iic T)}
  have hm (t) : MeasurableSet[F t] G := by
    exact (Filtration.IsComplete.measurableSet_of_null (μ := P)
      (show P Gᶜ = 0 from mem_ae_iff.mp hg) t).of_compl
  let K := fun n t => G.indicator (U n t)
  have hK (ω : Ω) (T : ℝ≥0) : UniformCauchySeqOn (fun n t => K n t ω) atTop (Iic T) := by
    by_cases hw : ω ∈ G
    · simpa only [K,indicator_of_mem hw] using hw T
    · apply Metric.uniformCauchySeqOn_iff.mpr
      intro ε hε
      exact ⟨0,fun _ _ _ _ _ _ => by simp [K,hw,hε]⟩
  let M := fun t ω => limUnder atTop (fun n => K n t ω)
  have ht (ω : Ω) (t : ℝ≥0) : Tendsto (fun n => K n t ω) atTop (𝓝 (M t ω)) := by
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete ((hK ω t).cauchySeq (mem_Iic.mpr le_rfl))
    unfold M
    rw [hl.limUnder_eq]
    exact hl
  have hu (ω : Ω) (T : ℝ≥0) : TendstoUniformlyOn (fun n t => K n t ω)
      (fun t => M t ω) atTop (Iic T) :=
    (hK ω T).tendstoUniformlyOn_of_tendsto fun t _ => ht ω t
  refine ⟨M,?_,?_,?_,?_⟩
  · intro t
    let : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable (f := fun n => K n t) _
      (tendsto_pi_nhds.mpr fun ω => ht ω t)
    intro n
    exact (Finset.measurable_fun_sum (S n) (f := fun i ω => c i t ω • b i)
      (fun i _ => (had i t).smul measurable_const)).indicator (hm t)
  · intro ω
    refine cadlag_of_uniform (f := fun n t => K n t ω) (fun n => ?_) (hu ω)
    by_cases hw : ω ∈ G
    · simpa only [K,indicator_of_mem hw,U] using cadlag_sum b c hc (S n) ω
    · simp only [K,indicator_of_notMem hw]
      exact IsCadlag.const
  · filter_upwards [hg] with ω hw i t
    change ω ∈ G at hw
    refine tendsto_nhds_unique (tendsto_const_nhds.inner (ht ω t))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hs i] with n hn
    rw [show K n t ω = U n t ω from indicator_of_mem hw _]
    exact (read_sum b (S n) (fun j => c j t ω) hn).symm
  · intro hcont ω
    have hc' (n : ℕ) : Continuous (fun t => K n t ω) := by
      by_cases hw : ω ∈ G
      · simp only [K,indicator_of_mem hw,U]
        exact continuous_finsetSum _ (fun i _ => (hcont i ω).smul continuous_const)
      · simp only [K,indicator_of_notMem hw]
        exact continuous_const
    rw [continuous_iff_continuousAt]
    intro t
    exact ((hu ω (t+1)).continuousOn (Eventually.of_forall
      fun n => (hc' n).continuousOn).frequently).continuousAt (Iic_mem_nhds (by simp))

end Unified.Tail

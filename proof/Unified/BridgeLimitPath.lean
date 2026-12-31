import Mathlib.Topology.Order.Cadlag
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.BridgeLimit

/-- Uniform convergence on every compact time interval preserves càdlàg paths. -/
theorem cadlag_of_uniform {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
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

/-- Approximation by countably many deterministic reads from the right. -/
theorem joint_of_right {Ω : Type*} [MeasurableSpace Ω] {I : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (I t)) (hc : ∀ ω, IsRightContinuous (fun t => I t ω)) :
    Measurable (Function.uncurry I) := by
  classical
  let p (k n : ℕ) (z : ℝ≥0 × Ω) :=
    denseSeq ℝ≥0 n ∈ Ioo z.1 (z.1 + 1 / ((k:ℝ≥0)+1))
  have hex (k : ℕ) (z : ℝ≥0 × Ω) : ∃ n, p k n z :=
    (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  let q (k : ℕ) (z : ℝ≥0 × Ω) := denseSeq ℝ≥0 (Nat.find (hex k z))
  have hq (k : ℕ) (z : ℝ≥0 × Ω) :
      q k z ∈ Ioo z.1 (z.1 + 1 / ((k:ℝ≥0)+1)) := Nat.find_spec (hex k z)
  have hm' (k : ℕ) : Measurable (fun z : ℝ≥0 × Ω => I (q k z) z.2) := by
    apply Measurable.find (f := fun n z => I (denseSeq ℝ≥0 n) z.2)
      (p := p k) (fun n => (hm (denseSeq ℝ≥0 n)).comp (f := Prod.snd) measurable_snd) _ (hex k)
    intro n
    exact (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_const))
  apply measurable_of_tendsto_metrizable hm'
  apply tendsto_pi_nhds.mpr
  intro z
  have ht : Tendsto (fun k => q k z) atTop (𝓝 z.1) := by
    have hl : Tendsto (fun k : ℕ => z.1 + 1/((k:ℝ≥0)+1)) atTop (𝓝 z.1) := by
      simpa using (tendsto_const_nhds (x := z.1)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun k => (hq k z).1.le) (fun k => (hq k z).2.le)
  exact (hc z.2 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun k => (hq k z).1⟩)

/-- Telescoping a dyadic bound on adjacent differences. -/
theorem geometric_uniform {f : ℕ → ℝ≥0 → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ t ≤ (n : ℝ≥0), |f n t - f (n+1) t| ≤ (1/2:ℝ)^n)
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
      rw [Real.dist_eq (f n t), pow_succ]
      linarith [hstep.1 t ht']
  intro m hm n hn t ht
  apply (dist_triangle _ (f K t) _).trans_lt
  rw [dist_comm (f m t)]
  linarith [hb m hm t ht, hb n hn t ht, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m,
    pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

end Unified.BridgeLimit

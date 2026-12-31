import Unified.Local16.VectorCauchy

/-! Fixed-horizon Banach version of the outer-event argument of
BridgeLimit. The extraction works without any measurability hypotheses. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {X : ℕ → ℝ≥0 → Ω → E}

def UniformCauchy (Q : Measure Ω) (T : ℝ≥0) (X : ℕ → ℝ≥0 → Ω → E) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun p : ℕ × ℕ =>
    Q {ω | ∃ t ≤ T, ε < ‖X p.1 t ω - X p.2 t ω‖}) atTop (𝓝 0)

theorem extract (h : UniformCauchy Q T X) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂Q, UniformCauchySeqOn (fun n t => X (φ n) t ω) atTop (Iic T) := by
  have he (k : ℕ) := (h ((1/2:ℝ)^k) (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < (2⁻¹:ℝ≥0∞)^k from pos_iff_ne_zero.mpr
      (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))
  choose N hN using fun k => eventually_atTop_prod_self'.mp (he k)
  let φ (k : ℕ) := max k (max (N k) (N (k-1)))
  let S (k : ℕ) := {ω | ∃ t ≤ T, (1/2:ℝ)^k < ‖X (φ k) t ω - X (φ (k+1)) t ω‖}
  have hS (k : ℕ) : Q (S k) ≤ (2⁻¹:ℝ≥0∞)^k :=
    (hN k (φ k) (le_max_of_le_right (le_max_left _ _)) (φ (k+1))
      (le_max_of_le_right (le_max_right _ _))).le
  have hsum : (∑' k, Q (S k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (f := fun k => Q (S k))
      (g := fun k => (2⁻¹:ℝ≥0∞)^k) hS)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨φ,tendsto_atTop_mono (fun k => le_max_left k _) tendsto_id,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hw
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨K,hεK⟩ := (hg.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))).exists
  obtain ⟨k,hk⟩ := eventually_atTop.1 hw
  let j := max k K
  have hj : (1/2:ℝ)^j ≤ (1/2:ℝ)^K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right ..)
  have hb (n : ℕ) (hn : j ≤ n) (t : ℝ≥0) (ht : t ∈ Iic T) :
      dist (X (φ j) t ω) (X (φ n) t ω) ≤ 2 * ((1/2:ℝ)^j - (1/2:ℝ)^n) := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hs : ‖X (φ n) t ω - X (φ (n+1)) t ω‖ ≤ (1/2:ℝ)^n :=
        le_of_not_gt fun hh => hk n ((le_max_left ..).trans hn) ⟨t,ht,hh⟩
      apply (dist_triangle _ (X (φ n) t ω) _).trans
      rw [dist_eq_norm (X (φ n) t ω),pow_succ]
      linarith
  refine ⟨j,fun m hm n hn t ht => ?_⟩
  apply (dist_triangle _ (X (φ j) t ω) _).trans_lt
  rw [dist_comm (X (φ m) t ω)]
  linarith [hb m hm t ht,hb n hn t ht,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m,
    pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

theorem exists_ucp [CompleteSpace E] (h : UniformCauchy Q T X) :
    ∃ J : ℝ≥0 → Ω → E, (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂Q, TendstoUniformlyOn (fun n t => X (φ n) t ω) (fun t => J t ω) atTop (Iic T)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
        Q {ω | ∃ t ≤ T, ε < ‖X n t ω - J t ω‖}) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hc⟩ := extract h
  let J := fun t ω => limUnder atTop (fun n => X (φ n) t ω)
  have hu : ∀ᵐ ω ∂Q, TendstoUniformlyOn (fun n t => X (φ n) t ω)
      (fun t => J t ω) atTop (Iic T) := by
    filter_upwards [hc] with ω hw
    refine hw.tendstoUniformlyOn_of_tendsto fun t ht => ?_
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (hw.cauchySeq ht)
    unfold J
    rw [hx.limUnder_eq]
    exact hx
  refine ⟨J,⟨φ,hφ,hu⟩,fun ε hε => tendsto_order.mpr ⟨fun _ hh => (not_lt_of_ge bot_le hh).elim,?_⟩⟩
  intro δ hδ
  obtain ⟨d,hd,hdδ⟩ := exists_between hδ
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self'.mp ((h ε hε).eventually (gt_mem_nhds hd))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hφ.eventually (eventually_ge_atTop N))
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (max_limit (X := fun i t ω => X n t ω - X (φ (i+k)) t ω)
    (b := fun _ => d) ?_ (fun i => (hN n hn _ (hk _ (Nat.le_add_left k i))).le)
    tendsto_const_nhds) hdδ
  filter_upwards [hu] with ω hw t ht
  exact tendsto_const_nhds.sub ((hw.tendsto_at ht).comp (tendsto_add_atTop_nat k))

end Unified.Local16.Vector

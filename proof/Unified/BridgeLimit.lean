import Unified.BridgeLimitPath

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.BridgeLimit

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → ℝ≥0 → Ω → ℝ}

def CauchyUCP (P : Measure Ω) (M : ℕ → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun nm : ℕ × ℕ =>
    P {ω | ∃ t ≤ T, ε < |M nm.1 t ω - M nm.2 t ω|}) atTop (𝓝 0)

/-- A diagonal subsequence is pathwise uniformly Cauchy simultaneously
on every finite interval, with no measurability assumption on the bad sets. -/
theorem extract (h : CauchyUCP P M) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, UniformCauchySeqOn (fun n t => M (φ n) t ω) atTop (Iic T) := by
  have he (k : ℕ) := (h k ((1/2:ℝ)^k) (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < (2⁻¹:ℝ≥0∞)^k from pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))
  choose N hN using fun k => eventually_atTop_prod_self'.mp (he k)
  let φ (k : ℕ) := max k (max (N k) (N (k-1)))
  let E (k : ℕ) := {ω | ∃ t ≤ (k:ℝ≥0),
    (1/2:ℝ)^k < |M (φ k) t ω - M (φ (k+1)) t ω|}
  have hE (k : ℕ) : P (E k) ≤ (2⁻¹:ℝ≥0∞)^k := by
    apply le_of_lt
    exact hN k (φ k) (le_max_of_le_right (le_max_left _ _)) (φ (k+1))
      (le_max_of_le_right (le_max_right _ _))
  have hsum : (∑' k, P (E k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (f := fun k => P (E k)) (g := fun k => (2⁻¹:ℝ≥0∞)^k) hE)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨φ,tendsto_atTop_mono (fun k => le_max_left k _) tendsto_id,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω T
  refine geometric_uniform ?_ T
  filter_upwards [hω] with n hn t ht
  exact le_of_not_gt fun hh => hn ⟨t,ht,hh⟩

/-- An exceptional deviation at a single time persists against every
sufficiently late member of a pathwise convergent subsequence. The countable
increasing union argument also applies to nonmeasurable deviation events. -/
theorem of_subsequence {φ : ℕ → ℕ} {I : ℝ≥0 → Ω → ℝ}
    (h : CauchyUCP P M) (hφ : Tendsto φ atTop atTop)
    (hp : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k => M (φ k) t ω) atTop (𝓝 (I t ω)))
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |M n t ω - I t ω|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hlt => (not_lt_of_ge bot_le hlt).elim,?_⟩
  intro δ hδ
  obtain ⟨d,hd,hdδ⟩ := exists_between hδ
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self'.mp
    ((h T ε hε).eventually (gt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop N] with n hn
  let E (k : ℕ) := {ω | ∃ t ≤ T, ε < |M n t ω - M (φ k) t ω|}
  let S (i : ℕ) := {ω | ∀ k ≥ i, ω ∈ E k}
  have hmono : Monotone S := by
    intro i j hij ω hω k hk
    exact hω k (hij.trans hk)
  have hsubset : {ω | ∃ t ≤ T, ε < |M n t ω - I t ω|} ≤ᵐ[P] ⋃ i, S i := by
    filter_upwards [hp] with ω hω
    rintro ⟨t,ht,he⟩
    have htend := ((tendsto_const_nhds (x := M n t ω)).sub (hω t)).abs
    obtain ⟨K,hK⟩ := eventually_atTop.1 (htend.eventually (lt_mem_nhds he))
    exact mem_iUnion.mpr ⟨K,fun k hk => ⟨t,ht,hK k hk⟩⟩
  refine lt_of_le_of_lt ((measure_mono_ae hsubset).trans ?_) hdδ
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro i
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop i).and (hφ.eventually (eventually_ge_atTop N))).exists
  exact (measure_mono (show S i ⊆ E k from fun _ hω => hω k hk)).trans
    (hN n hn (φ k) hk').le

/-- Completeness in uniform convergence in probability on compact intervals.
A single null-set modification supplies càdlàg paths everywhere. -/
theorem exists_limit {F : Filtration ℝ≥0 m} [F.IsComplete P]
    (had : ∀ n, Adapted F (M n)) (hc : ∀ n, ∀ᵐ ω ∂P, IsCadlag (fun t => M n t ω))
    (h : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun nm : ℕ × ℕ =>
      P {ω | ∃ t ≤ T, ε < |M nm.1 t ω - M nm.2 t ω|}) atTop (𝓝 0)) :
    ∃ I : ℝ≥0 → Ω → ℝ, Adapted F I ∧ Measurable (Function.uncurry I) ∧
      (∀ ω, IsCadlag (fun t => I t ω)) ∧ ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |M n t ω - I t ω|}) atTop (𝓝 0) := by
  classical
  obtain ⟨φ,hφ,hcau⟩ := extract h
  let G := {ω | (∀ n, IsCadlag (fun t => M n t ω)) ∧
    ∀ T : ℝ≥0, UniformCauchySeqOn (fun n t => M (φ n) t ω) atTop (Iic T)}
  have hg : ∀ᵐ ω ∂P, ω ∈ G := (ae_all_iff.mpr hc).and hcau
  have hmg (t) : MeasurableSet[F t] G := by
    exact (Filtration.IsComplete.measurableSet_of_null (μ := P)
      (show P Gᶜ = 0 from mem_ae_iff.mp hg) t).of_compl
  let K (n : ℕ) (t : ℝ≥0) := G.indicator (M (φ n) t)
  have hK (ω : Ω) (T : ℝ≥0) : UniformCauchySeqOn (fun n t => K n t ω) atTop (Iic T) := by
    by_cases hw : ω ∈ G
    · simpa only [K,indicator_of_mem hw] using hw.2 T
    · apply Metric.uniformCauchySeqOn_iff.mpr
      intro ε hε
      exact ⟨0,fun _ _ _ _ _ _ => by simp [K,hw,hε]⟩
  let I (t : ℝ≥0) (ω : Ω) := limUnder atTop (fun n => K n t ω)
  have hI (ω : Ω) (t : ℝ≥0) : Tendsto (fun n => K n t ω) atTop (𝓝 (I t ω)) := by
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete
      ((hK ω t).cauchySeq (mem_Iic.mpr le_rfl))
    unfold I
    rw [hl.limUnder_eq]
    exact hl
  have ha : Adapted F I := by
    intro t
    let : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable (f := fun n => K n t)
      (fun n => (had (φ n) t).indicator (hmg t))
    exact tendsto_pi_nhds.mpr fun ω => hI ω t
  have hcad (ω : Ω) : IsCadlag (fun t => I t ω) := by
    apply cadlag_of_uniform (f := fun n t => K n t ω) _
      (fun T => (hK ω T).tendstoUniformlyOn_of_tendsto fun t _ => hI ω t)
    intro n
    by_cases hw : ω ∈ G
    · simpa only [K,indicator_of_mem hw] using hw.1 (φ n)
    · simp only [K,indicator_of_notMem hw]
      exact IsCadlag.const
  refine ⟨I,ha,joint_of_right (fun t => (ha t).mono (F.le t) le_rfl)
    (fun ω => (hcad ω).isRightContinuous),hcad,of_subsequence h hφ ?_⟩
  filter_upwards [hg] with ω hw t
  simpa only [K,indicator_of_mem hw] using hI ω t

end Unified.BridgeLimit

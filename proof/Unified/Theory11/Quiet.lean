import Unified.Theory11.Unconditional
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


lemma primitive_quiet {ν : Measure Point} {H : Point → ℝ} {p : Point}
    (hn : ∀ n, ν (exhaustion α n).carrier ≠ ∞)
    (hm : Measurable H) (hp : H p = 0)
    (hu : ∀ᵐ q ∂ν, q.1 = p.1 → q = p) (n : ℕ) :
    Tendsto (fun r => primitive α ν H n p.1 - primitive α ν H n r) (𝓝[<] p.1) (𝓝 0) := by
  refine (primitive_jump (hn n) hm p.1).trans_eq ?_
  apply congrArg nhds
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem
    ((exhaustion α n).measurable.inter (measurableSet_eq_fun measurable_fst measurable_const))]
    with q hq h
  rw [hq h.2,hp]
  simp [clipMark]

theorem integral_quiet [F.IsComplete μ] (hi : Compensated N g I)
    (hc : ∀ ω, IsCadlag (fun v => I v ω)) :
    ∀ᵐ ω ∂μ, ∀ p : Point, N.N ω {p} ≠ 0 → 0 < p.1 → g (ω,p) = 0 →
      Tendsto (fun v => I v ω) (𝓝[<] p.1) (𝓝 (I p.1 ω)) := by
  have hh (T : ℕ) := ucp_subsequence
    (f := fun n v ω => primitive α (N.N ω) (fun q => g (ω,q)) n v)
    (g := I) (T := T) (hi.isIntegral T)
  choose j _ hj using hh
  filter_upwards [N.atomic_support,N.finite_on_exhaustion,time_inj N MeasurableEmbedding.id,
    ae_all_iff.mpr hj] with ω ha hn hs hw p hp ht hz
  have : NeBot (𝓝[<] p.1) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨T,hT⟩ := exists_nat_ge p.1
  obtain ⟨l,hl⟩ := (hc ω).tendsto_nhdsLT p.1
  have eq : |I p.1 ω - l| ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun k : ℕ => 2 * (1/2 : ℝ)^k) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul 2)
    filter_upwards [hw T] with k hk
    have hq := primitive_quiet (α := α) (H := fun q => g (ω,q)) (p := p)
      (fun n => (hn n).ne) (hi.predictable.measurable.comp measurable_prodMk_left) hz
      (ha.mono fun q hq he => hs hq hp (congrArg NNReal.toReal he)) (j T k)
    have hh' := (tendsto_const_nhds (x := I p.1 ω)).sub hl
    apply le_of_tendsto (by simpa using (hh'.sub hq).abs :
      Tendsto _ (𝓝[<] p.1) (𝓝 |I p.1 ω - l|))
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' := abs_le.mp (hk v ((show v < p.1 from hv).le.trans hT))
    have ht' := abs_le.mp (hk p.1 hT)
    exact abs_le.mpr (by constructor <;> linarith)
  exact hl.trans_eq (congrArg nhds (sub_eq_zero.mp (abs_nonpos_iff.mp eq)).symm)


lemma drift_left {V : ℝ≥0 → ℝ} (hi : IntegrableOn V (Ioc 0 t) clock) (hs : s < t) :
    Tendsto (fun v => ∫ w in Ioc s v, V w ∂clock) (𝓝[<] t) (𝓝 (∫ w in Ioc s t, V w ∂clock)) := by
  have hh := intervalIntegral.continuousOn_primitive_interval' ((clock_pull _ t).2 hi) left_mem_uIcc
  rw [uIcc_of_le (show (0 : ℝ) ≤ ↑t from t.val_nonneg)] at hh
  have h : Tendsto NNReal.toReal (𝓝[<] t) (𝓝[Icc (0:ℝ) t] (t:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using ⟨v.val_nonneg,(show v < t from hv).le⟩
  rw [← integral_diff hi hs.le le_rfl,(clock_pull _ t).1]
  apply (((hh t ⟨t.val_nonneg,le_rfl⟩).tendsto.comp h).sub_const _).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with v hv hv'
  rw [← integral_diff hi (show s < v from hv').le (show v < t from hv).le,(clock_pull _ v).1]
  rfl

/-- The capped solution has no jump at any actual above-cap point.
One exceptional set suffices even when the first point is random. -/
theorem after_quiet [F.IsComplete μ] (h : After P N τ T M a X) :
    ∀ᵐ ω ∂μ, ∀ p : Point, N.N ω {p} ≠ 0 → M < p.2.2 →
      p.1 ∈ Ioc (τ ω) (τ ω+T) → pre (X ω) p.1 = X ω p.1 := by
  have aux (i : ↥D) : ∀ᵐ ω ∂μ, ∀ p : Point, N.N ω {p} ≠ 0 → M < p.2.2 →
      p.1 ∈ Ioc (τ ω) (τ ω+T) → pre (X ω) p.1 i = X ω p.1 i := by
    obtain ⟨J,hj,_,hc,he⟩ := h.equation i
    filter_upwards [integral_quiet hj hc,he] with ω hw hh p hp hz ht
    have ht0 : 0 < p.1 := lt_of_le_of_lt bot_le ht.1
    have : NeBot (𝓝[<] p.1) := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
    have hi := hw p hp ht0 (by simp [futureField,noise,hz.not_ge])
    have hd := drift_left (drift_int P (compensation α M) p.1 i (h.paths ω)) ht.1
    apply tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp
      ((h.paths ω).tendsto_nhdsLT_leftLim p.1))
    rw [(hh _ ⟨ht.1.le,ht.2⟩).2]
    apply ((tendsto_const_nhds.add hd).add (hi.sub_const _)).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with v hv hv'
    exact (hh v ⟨(show τ ω < v from hv').le,(show v < p.1 from hv).le.trans ht.2⟩).2.symm
  filter_upwards [ae_all_iff.mpr aux] with ω hw p hp hz ht using funext fun i => hw i p hp hz ht


end Unified.Theory11

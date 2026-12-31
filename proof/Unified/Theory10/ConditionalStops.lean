import Unified.Theory10.Paths

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)
    {f : Ω × Point → ℝ} {σ τ : Ω → WithTop ℝ≥0}

/-- Dominated convergence in the conditional isometry, including inputs
not square integrable under the original law. -/
theorem retained_dominated (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hf : MemLp f 2 ((capMeasure D B).prod (intensity a))) {u : ℕ → Ω × Point → ℝ}
    (hu : ∀ n, MarkedPredictable F (u n)) (hr : ∀ n, RetainedOn B (u n))
    (hv : ∀ n, MemLp (u n) 2 ((capMeasure D B).prod (intensity a)))
    (hd : ∀ n z, |u n z| ≤ |f z|) (hl : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => retainedIntegral D B (hu n) (hr n) (hv n)) atTop
      (𝓝 (retainedIntegral D B h hs hf)) := by
  let ν := (capMeasure D B).prod (intensity a)
  have he : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun z => 4 * f z ^ 2)
      (fun n => ((hv n).sub hf).integrable_sq.1) (hf.integrable_sq.const_mul 4)
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hd n z) 2
      simp only [sq_abs] at hh
      nlinarith [sq_nonneg (u n z + f z)]
    simpa using ((hl z).sub (tendsto_const_nhds (x := f z))).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp he
  simp only [Real.sqrt_zero] at ht
  apply ht.congr
  intro n
  unfold retainedIntegral
  rw [← map_sub,LinearIsometry.norm_map]
  change Real.sqrt (∫ z, (u n z - f z)^2 ∂ν) = ‖(hv n).toLp _ - hf.toLp _‖
  rw [← Real.sqrt_sq (norm_nonneg ((hv n).toLp _ - hf.toLp _)),
    ← real_inner_self_eq_norm_sq,L2.inner_def,← MemLp.toLp_sub]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [((hv n).sub hf).coeFn_toLp] with z hz
  simp [hz,sq]

theorem piece_limit (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hσ : IsStoppingTime F σ)
    (hf : MemLp (stopped σ f) 2 ((capMeasure D B).prod (intensity a))) (t : ℝ≥0)
    {u : ℕ → Ω × Point → ℝ} (hu : Approx a F f u) :
    TendstoInMeasure (capMeasure D B)
      (fun n => D.process ((hu.finite n).pred.stopped hσ)
        (stopped_memLp hσ (hu.finite n).square) t) atTop (capPiece D B h hs hσ hf t) := by
  let ht := isStoppingTime_const F t
  have hr (n : ℕ) : RetainedOn B (u n) := by
    intro z hz
    exact abs_nonpos_iff.mp ((hu.dom n z).trans (by rw [hs z hz,abs_zero]))
  have hx (n : ℕ) := predictable_switch D B
    (((hu.finite n).pred.stopped hσ).stopped ht)
    (stopped_retained B (stopped_retained B (hr n) σ) _)
    (stopped_memLp ht (stopped_memLp hσ (hu.finite n).square))
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  refine TendstoInMeasure.congr (fun n => (hx n).trans (hac.ae_eq
    (D.process_ae ((hu.finite n).pred.stopped hσ) (stopped_memLp hσ (hu.finite n).square) t).symm))
    EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp ?_)
  unfold capPiece
  refine retained_dominated D B _ _ _ _ _ _ ?_ ?_
  · intro n z
    simp only [stopped,indicator]
    split_ifs <;> first | exact hu.dom n z | exact le_rfl
  intro z
  simp only [stopped,indicator]
  split_ifs <;> first | exact hu.lim z | exact tendsto_const_nhds

theorem piece_overlap (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (hx : MemLp (stopped σ f) 2 ((capMeasure D B).prod (intensity a)))
    (hy : MemLp (stopped τ f) 2 ((capMeasure D B).prod (intensity a))) (t : ℝ≥0) :
    ∀ᵐ ω ∂capMeasure D B, (t : WithTop ℝ≥0) ≤ σ ω → (t : WithTop ℝ≥0) ≤ τ ω →
      capPiece D B h hs hσ hx t ω = capPiece D B h hs hτ hy t ω := by
  have hu := canonical h a
  obtain ⟨j,hj,hjω⟩ := (piece_limit D B h hs hσ hx t hu).exists_seq_tendsto_ae
  have hu' : Approx a F f (fun n => trunc (exhaustion a) Nat.cast f (j n)) :=
    ⟨fun n => hu.finite (j n),fun n => hu.dom (j n),fun z => (hu.lim z).comp hj.tendsto_atTop⟩
  obtain ⟨k,hk,hkω⟩ := (piece_limit D B h hs hτ hy t hu').exists_seq_tendsto_ae
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  filter_upwards [hjω,hkω,hac.ae_le (ae_all_iff.mpr fun i =>
    D.process_stopped_agrees (hu.finite i).pred (hu.finite i).square hσ t),
    hac.ae_le (ae_all_iff.mpr fun i =>
    D.process_stopped_agrees (hu.finite i).pred (hu.finite i).square hτ t)] with ω h1 h2 h3 h4
  intro h5 h6
  exact tendsto_nhds_unique (h1.comp hk.tendsto_atTop)
    (h2.congr' (Eventually.of_forall fun n => (h4 (j (k n)) h6).trans (h3 (j (k n)) h5).symm))

/-- The Q-local construction is intrinsic, even for stops and integrands
without a square certificate under P. -/
theorem conditional_unique (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (L K : Localization a (capMeasure D B) F f) (t : ℝ≥0) :
    capLocal D B h hs L t =ᵐ[capMeasure D B] capLocal D B h hs K t := by
  classical
  filter_upwards [L.cover t,K.cover t,ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    piece_overlap D B h hs (L.stop i) (K.stop j) (L.square i) (K.square j) t]
    with ω hx hy he
  rw [capLocal,capLocal,dite_eq_left hx,dite_eq_left hy]
  exact he _ _ (Nat.find_spec hx) (Nat.find_spec hy)

theorem arbitrary_switch (h : MarkedPredictable F f) (hs : RetainedOn B f)
    (L : Localization a P F f) (K : Localization a (capMeasure D B) F f) (t : ℝ≥0) :
    D.localized h L t =ᵐ[capMeasure D B] capLocal D B h hs K t :=
  (localized_switch D B h hs L t).trans (conditional_unique D B h hs _ K t)

end Unified.Theory10
#print axioms Unified.Theory10.arbitrary_switch

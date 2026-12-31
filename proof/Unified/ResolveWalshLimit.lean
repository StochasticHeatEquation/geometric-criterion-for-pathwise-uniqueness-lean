import Unified.ResolveWalshEnergy

/-! Pass the capped exponential identity to predictable integrals. The cap
is inactive eventually along a subsequence with convergent energies. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian.WalshExp
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)

omit [IsProbabilityMeasure P] in
lemma exchange {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ≥0∞}
    {g : Ω → ℝ≥0∞} {M B : ℝ≥0∞} (hB : B < ∞)
    (hm : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hi : ∀ n, (∫⁻ ω, f n ω ∂μ) = M)
    (hs : ∀ n, (∫⁻ ω, (f n ω)^2 ∂μ) ≤ B) :
    (∫⁻ ω, g ω ∂μ) = M := by
  apply le_antisymm
  · refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u:=atTop) hm).trans ?_)
    · filter_upwards [h] with ω hw using hw.liminf_eq.ge
    simp_rw [hi]
    simp
  have hε {e : ℝ≥0∞} (he : 0 < e) (he' : e < ∞) :
      M ≤ (∫⁻ ω, g ω ∂μ) + e*B := by
    have hlim := tendsto_lintegral_of_dominated_convergence (μ:=μ)
      (F:=fun n ω => min (f n ω) e⁻¹) (f:=fun ω => min (g ω) e⁻¹)
      (fun _ => e⁻¹) (fun n => (hm n).min measurable_const)
      (fun _ => ae_of_all _ fun _ => min_le_right ..)
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr he.ne') (measure_ne_top _ _))
      (h.mono fun ω hw => hw.min tendsto_const_nhds)
    refine le_trans ?_ (add_le_add (lintegral_mono fun _ => min_le_left _ e⁻¹) le_rfl)
    refine ge_of_tendsto (hlim.add_const (e*B)) (Eventually.of_forall fun n => ?_)
    rw [← hi n]
    refine le_trans (b:=∫⁻ ω, min (f n ω) e⁻¹ + e*(f n ω)^2 ∂μ)
      (lintegral_mono ?_) ?_
    · intro ω
      rcases le_total (f n ω) e⁻¹ with hv|hv
      · exact (min_eq_left hv).symm.le.trans le_self_add
      refine le_add_left ?_
      rw [sq,← mul_assoc]
      exact le_mul_of_one_le_left' ((ENNReal.mul_inv_cancel he.ne' he'.ne).symm.le.trans
        (mul_le_mul_right hv _))
    rw [lintegral_add_left ((hm n).min measurable_const),lintegral_const_mul' _ _ he'.ne]
    exact add_le_add le_rfl (mul_le_mul_right (hs n) _)
  have ht := (ENNReal.continuous_mul_const hB.ne).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
  simp only [Function.comp_def,ENNReal.ofReal_zero,zero_mul] at ht
  have ht' := ht.const_add (∫⁻ ω, g ω ∂μ)
  rw [add_zero] at ht'
  exact ge_of_tendsto ht' (Eventually.of_forall fun n =>
    hε (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_lt_top)

variable {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem seq_limit (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (full P)) :
    ∃ r : ℕ → GridRep P F, ∀ᵐ ω ∂P,
      Tendsto (fun n => (r n).grid.integral (r n).data W ω) atTop
        (𝓝 (predictableIntegral W h hf ω)) ∧
      Tendsto (fun n => budget (r n).grid (r n).data ω) atTop
        (𝓝 (pathSq (zeroExtendField H) ω)) := by
  have hx := h.mem_closure hf
  change hf.toLp _ ∈ closure (Set.range (GridRep.field (P := P) (F := F))) at hx
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hu
  have hu' : Tendsto (fun k => (a k).field) atTop (𝓝 (hf.toLp _)) := by simpa only [ha] using hlim
  have hv : Tendsto (fun k => (a k).value W) atTop (𝓝 (predictableIntegral W h hf)) := by
    have hc := (closureIntegral W).continuous.continuousAt.tendsto.comp
      (tendsto_subtype_rng.mpr hu' :
        Tendsto (fun k => Submodule.inclusion (elementarySubspace P F).le_topologicalClosure (a k).element)
          atTop (𝓝 ⟨_,h.mem_closure hf⟩))
    simpa only [Function.comp_def,closureIntegral_grid,predictableIntegral] using hc
  obtain ⟨j,hj,hj'⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  obtain ⟨k,hk,hk'⟩ := (pathSq_limit (fun i => (a (j i)).grid.field_memLp (a (j i)).data) hf
    (hu'.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun n => a (j (k n)),?_⟩
  filter_upwards [hj',hk',ae_all_iff.mpr fun n =>
    ((a n).grid.memLp_integral (a n).data W).coeFn_toLp] with ω hw hv' he
  constructor
  · exact (hw.comp hk.tendsto_atTop).congr (fun n => he _)
  · exact hv'.congr (fun n => (budget_eq W _ _ ω).symm)

theorem bounded_exp (h : PredictableField F H) (hf : MemLp (zeroExtendField H) 2 (full P))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ᵐ ω ∂P, pathSq (zeroExtendField H) ω < L)
    (l : ℝ) {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    (∫⁻ ω in A, posExp (l * predictableIntegral W h hf ω -
      l^2 * pathSq (zeroExtendField H) ω / 2) ∂P) = P A := by
  obtain ⟨r,hr⟩ := seq_limit W h hf
  let f (n : ℕ) (ω : Ω) := posExp (logGrid W (r n).grid (r n).data L l ω)
  refine exchange (f:=f) (B:=posExp (l^2 * L)) ENNReal.ofReal_lt_top
    (fun n => (Real.measurable_exp.comp (logGrid_meas W _ _ L l)).ennreal_ofReal)
    ?_ (fun n => grid_exp W _ _ L l hA) ?_
  · filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae hb] with ω hw hlt
    have ht := ((hw.1.const_mul l).sub ((hw.2.const_mul (l^2)).div_const 2))
    refine (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ht)).congr' ?_
    filter_upwards [hw.2.eventually (gt_mem_nhds hlt)] with n hn
    exact congrArg posExp (logGrid_eq W _ _ L l ω hn.le).symm
  · intro n
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simpa only [Real.eNorm_of_nonneg (Real.exp_pos _).le,f,posExp] using
      grid_second W (r n).grid (r n).data hL l

end Unified.Gaussian.WalshExp
#print axioms Unified.Gaussian.WalshExp.bounded_exp

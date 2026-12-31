import CMSlicePast
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A joint L² approximation admits a subsequence converging in L² on
almost every section. All costs are computed before taking Lp quotients. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

theorem cost_subseq {c : ℕ → Sample W ν → ℝ≥0∞}
    (hm : ∀ i, Measurable (c i)) (hf : ∀ i, (∫⁻ z, c i z ∂law W ν) ≠ ∞)
    (ht : Tendsto (fun i => ∫⁻ z, c i z ∂law W ν) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a ∂ν,
      Tendsto (fun i => ∫⁻ ω, c (k i) (slice W ν a ω) ∂P) atTop (𝓝 0) := by
  let C (i : ℕ) (a : E) := ∫⁻ ω, c i (slice W ν a ω) ∂P
  let g (i : ℕ) (a : E) := (C i a).toReal
  have hg (i : ℕ) : AEStronglyMeasurable (g i) ν :=
    (slice_integral W ν (hm i)).1.ennreal_toReal.aestronglyMeasurable
  have hn (i : ℕ) : ∀ᵐ a ∂ν, C i a < ∞ := slice_finite W ν (hm i) (hf i)
  have he (i : ℕ) : eLpNorm (g i - (0 : E → ℝ)) 1 ν = ∫⁻ z, c i z ∂law W ν := by
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hg i),← (slice_integral W ν (hm i)).2]
    apply lintegral_congr_ae
    filter_upwards [hn i] with a h
    change ‖(C i a).toReal‖ₑ = C i a
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h.ne]
  have hh : TendstoInMeasure ν g atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
      (ht.congr' (Eventually.of_forall fun i => (he i).symm))
  obtain ⟨k,hk,hu⟩ := hh.exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [hu,ae_all_iff.mpr hn] with a ha h
  exact (ENNReal.tendsto_toReal_zero_iff (f:=fun i => C (k i) a) (fun i => (h (k i)).ne)).mp ha

def cost (f : ℝ × Ω × ℝ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x : Plane, ‖f (reorder (ω,x))‖ₑ ^ (2:ℝ≥0∞).toReal ∂volume

omit [IsProbabilityMeasure P] in
theorem cost_meas {f : ℝ × Ω × ℝ → ℝ} (hf : Measurable f) : Measurable (cost f) := by
  have h : Measurable (reorder (Ω:=Ω)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  exact ((hf.comp h).eNorm.pow_const (2:ℝ≥0∞).toReal).lintegral_prod_right'

theorem cost_eq {f : ℝ × Ω × ℝ → ℝ} (hf : MemLp f 2 (fieldMeasure P)) :
    (∫⁻ ω, cost f ω ∂P) = eLpNorm f 2 (fieldMeasure P) ^ (2:ℝ≥0∞).toReal := by
  let g := f ∘ (reorder (Ω:=Ω))
  have hg : MemLp g 2 (P.prod volume) := hf.comp_measurePreserving (reorder_mp P)
  have h : AEMeasurable (fun x => ‖g x‖ₑ ^ (2:ℝ≥0∞).toReal) (P.prod volume) :=
    hg.aestronglyMeasurable.eNorm.pow_const _
  change (∫⁻ ω, ∫⁻ x : Plane, ‖g (ω,x)‖ₑ ^ (2:ℝ≥0∞).toReal ∂volume ∂P) = _
  rw [← lintegral_prod _ h,← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (reorder_mp P),
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num)

theorem cost_finite {f : ℝ × Ω × ℝ → ℝ} (hf : MemLp f 2 (fieldMeasure P)) :
    (∫⁻ ω, cost f ω ∂P) ≠ ∞ := by
  rw [cost_eq hf]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hf.eLpNorm_lt_top.ne

theorem cost_limit {f : ℕ → ℝ × Ω × ℝ → ℝ} {g : ℝ × Ω × ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (fieldMeasure P)) (hg : MemLp g 2 (fieldMeasure P)) :
    Tendsto (fun i => (hf i).toLp (f i)) atTop (𝓝 (hg.toLp g)) ↔
      Tendsto (fun i => ∫⁻ ω, cost (f i - g) ω ∂P) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg]
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  constructor
  · intro h
    have e := h.ennrpow_const (2:ℝ≥0∞).toReal
    rw [ENNReal.zero_rpow_of_pos hp] at e
    exact e.congr' (Eventually.of_forall fun i => (cost_eq ((hf i).sub hg)).symm)
  · intro h
    have e := h.ennrpow_const (1/(2:ℝ≥0∞).toReal)
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at e
    apply e.congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [cost_eq ((hf i).sub hg),← ENNReal.rpow_mul,one_div,mul_inv_cancel₀ hp.ne',
      ENNReal.rpow_one]

theorem grid_meas (r : GridRep P F) : Measurable (r.grid.productField r.data) := by
  unfold ElementaryGrid.productField ElementaryGrid.field
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  simp only [Set.indicator,ElementarySlab.spatial]
  refine Measurable.ite (measurable_fst measurableSet_Ioc) ?_ measurable_const
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  exact Measurable.ite (measurable_snd.snd ((r.data i).cell j).measurable)
    ((((r.data i).measurable j).mono (F.le _) le_rfl).comp measurable_snd.fst) measurable_const

end DotCM.Mix
#check @DotCM.Mix.cost_subseq
#print axioms DotCM.Mix.cost_subseq
#check @DotCM.Mix.cost_meas
#print axioms DotCM.Mix.cost_meas
#check @DotCM.Mix.cost_eq
#print axioms DotCM.Mix.cost_eq
#check @DotCM.Mix.cost_finite
#print axioms DotCM.Mix.cost_finite
#check @DotCM.Mix.cost_limit
#print axioms DotCM.Mix.cost_limit
#check @DotCM.Mix.grid_meas
#print axioms DotCM.Mix.grid_meas

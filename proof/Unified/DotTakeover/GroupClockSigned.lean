import Unified.Local20.Unweight
import Unified.Local20.Jordan
import Unified.ConvMild

/- The coefficient may change sign. The truncation argument needs an
   absolute bound and does not require positivity of either field. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Unified.Local20.SignedCut

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b X H : Ω → Field} {a B N : ℝ}

def extension (H : Ω → Field) (w : Ω) (p : ℝ × ℝ) :=
  readField H p.1.toNNReal w p.2

theorem extension_meas (p : Tail.Pred F (readField H)) (w : Ω) :
    Measurable (extension H w) :=
  p.meas.comp (measurable_const.prodMk measurable_id)

omit m in
theorem extension_ae (H : Ω → Field) (w : Ω) : extension H w =ᵐ[slab] H w := by
  filter_upwards [slab_time_ae] with p hp
  simp [extension,readField,Real.coe_toNNReal _ hp.1]

def Bound (P : Measure Ω) (B N : ℝ) (b : Ω → Field) : Prop :=
  ∀ᵐ w ∂P, ∀ᵐ p ∂slab, |b w p| ≤ B ∧ (N < |p.2| → b w p = 0)

def Mean (P : Measure Ω) (X : Ω → Field) : Prop :=
  (∫⁻ w, eLpNorm' (weight • X w) 2 slab ∂P) < ∞

theorem signed_clock (ha : 1 < a) (ha' : a ≤ 2)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X) :
    (∀ᵐ w ∂P, Tail.clock a 0 1 (rawDriver (linearInput b X)) w ≠ ∞) ∧
    (∫⁻ w, Tail.clock a 0 1 (rawDriver (linearInput b X)) w ^ (1/a) ∂P) < ∞ := by
  have ha₀ := zero_lt_one.trans ha
  obtain ⟨C,hC,hc⟩ := raw_clock_bound (Ω := Ω) ha₀
  obtain ⟨D,hD,hd⟩ := truncated_input ha ha' (abs_nonneg B) (abs_nonneg N)
  have hraw : rawDriver (linearInput (extension b) (extension X)) =
      rawDriver (linearInput b X) := by
    funext s w z
    simp only [rawDriver,linearInput,Pi.mul_apply,extension,readField,Real.toNNReal_coe]
  have hu : ∀ᵐ w ∂P, Tail.clock a 0 1 (rawDriver (linearInput b X)) w ^ (1/a) ≤
      C * D * eLpNorm' (weight • X w) 2 slab := by
    filter_upwards [hb] with w hw
    rw [← hraw,mul_assoc]
    have hmul : Measurable (linearInput (extension b) (extension X) w) :=
      (extension_meas pb w).mul (extension_meas px w)
    refine (hc _ w hmul).trans (mul_le_mul_right ?_ _)
    have he : weight • extension X w =ᵐ[slab] weight • X w := by
      filter_upwards [extension_ae X w] with p hp
      change weight p * extension X w p = weight p * X w p
      rw [hp]
    rw [← eLpNorm'_congr_ae (q := 2) he]
    apply hd (extension b w) (extension X w)
      (measurable_weight.smul (extension_meas px w)).aestronglyMeasurable
    filter_upwards [extension_ae b w,hw] with p hp hu
    rw [hp]
    exact ⟨hu.1.trans (le_abs_self B),fun ht => hu.2 ((le_abs_self N).trans_lt ht)⟩
  have hf : (∫⁻ w, Tail.clock a 0 1 (rawDriver (linearInput b X)) w ^ (1/a) ∂P) < ∞ := by
    refine (lintegral_mono_ae hu).trans_lt ?_
    have hCD := ENNReal.mul_lt_top hC hD
    rw [lintegral_const_mul' _ _ hCD.ne]
    exact ENNReal.mul_lt_top hCD hx
  refine ⟨?_,hf⟩
  have hm := ((raw_pred (linear_pred pb px)).clock a 0 1).pow_const (1/a)
  filter_upwards [ae_lt_top hm hf.ne] with w hw ht
  rw [ht,ENNReal.top_rpow_of_pos (by positivity)] at hw
  exact lt_irrefl _ hw

omit m in
theorem map_clock (ha : 0 < a) (H : Ω → Field) (w : Ω) :
    Tail.clock a 0 1 (driver H) w ≤
      ‖restrictHeat‖ₑ ^ a * Tail.clock a 0 1 (rawDriver H) w := by
  have hK := ENNReal.rpow_lt_top_of_nonneg ha.le (show ‖restrictHeat‖ₑ ≠ ∞ by finiteness)
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ hK.ne]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hK.ne]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← restrict_driver,← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (restrictHeat.le_opNorm _)

theorem weighted_finite (ha : 1 < a) (ha' : a ≤ 2)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X) :
    ∀ᵐ w ∂P, Tail.clock a 0 1 (driver (linearInput b X)) w ≠ ∞ := by
  have ha₀ := zero_lt_one.trans ha
  filter_upwards [(signed_clock ha ha' pb px hb hx).1] with w hw
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg ha₀.le (by finiteness : ‖restrictHeat‖ₑ ≠ ∞)).ne hw)
    (map_clock ha₀ _ _)

def initial (σ : Ω → SignedMeasure ℝ) (w : Ω) : Conv.Space :=
  Conv.init 1 (posStart (σ w)) - Conv.init 1 (negStart (σ w))

omit m in
theorem initial_ae (σ : Ω → SignedMeasure ℝ) (w : Ω) :
    initial σ w =ᵐ[slab] fun p =>
      HeatStart.evolve (posStart (σ w)) p.1 p.2 -
      HeatStart.evolve (negStart (σ w)) p.1 p.2 := by
  unfold initial
  filter_upwards [ae_mono slab_le (Lp.coeFn_sub (Conv.init 1 (posStart (σ w)))
    (Conv.init 1 (negStart (σ w)))),init_slab (posStart (σ w)),init_slab (negStart (σ w))]
    with p he ha hb
  rw [he,Pi.sub_apply,ha,hb]

theorem initial_mean {σ : Ω → SignedMeasure ℝ}
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P) :
    (∫⁻ w, ‖initial σ w‖ₑ ∂P) < ∞ := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd 1
  have hb (μ : FiniteMeasure ℝ) :
      ‖Conv.init 1 μ‖ ≤ C * μ.toMeasure.real univ :=
    norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := Conv.atom 1 0)
      (ae_of_all _ (hC 0))
  refine lt_of_le_of_lt (lintegral_mono ?_) (hi.const_mul C).hasFiniteIntegral
  intro w
  dsimp only
  rw [← ofReal_norm,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  · refine (norm_sub_le _ _).trans (le_trans (add_le_add (hb _) (hb _)) ?_)
    rw [← mul_add]
    obtain ⟨hp,hn⟩ := jordan_eval (σ w) MeasurableSet.univ
    rw [hp,hn]
    exact (show C * (((σ w).totalVariation.real univ + σ w univ)/2 +
      ((σ w).totalVariation.real univ - σ w univ)/2) = C * (σ w).totalVariation.real univ
      by ring).le.trans (le_abs_self _)

end Unified.Local20.SignedCut
#print axioms Unified.Local20.SignedCut.signed_clock
#print axioms Unified.Local20.SignedCut.weighted_finite
#print axioms Unified.Local20.SignedCut.initial_mean
#print axioms Unified.Local20.SignedCut.initial_ae

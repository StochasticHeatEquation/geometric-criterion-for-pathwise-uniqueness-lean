import L44.FlowPred
import L44.NoSource

/-! Actual L² heat columns. Initial data use the empty table from L43.
For the density, integrate the very same columns against q, with norm
controlled by the pathwise L¹ budget. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    (A : Heat) (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))

open Unified.Theory10.Window (slab slab_meas lag)
open Unified.Theory11.BandClosure



def sourceVector (A : Heat) (T : ℝ≥0) (q : Emission Ω) (ω : Ω) : Space :=
  ∫ z, q (ω,z) • A.atom T z.1 z.2 ∂box T univ

omit m in
theorem column_bound (T : ℝ≥0) (q : Emission Ω) (ω : Ω) (z : ℝ≥0 × ℝ) :
    ‖q (ω,z) • A.atom T z.1 z.2‖ ≤ ‖q (ω,z)‖ * heatNorm T := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (A.le _ (show 0 ≤ z.1 from bot_le) (by simp)) (norm_nonneg _)

omit [IsProbabilityMeasure P] in
theorem column_integrable (hq : Density F P T q) :
    ∀ᵐ ω ∂P, Integrable (fun z => q (ω,z) • A.atom T z.1 z.2) (box T univ) := by
  filter_upwards [hq.mass] with ω h
  exact (h.norm.mul_const (heatNorm T)).mono'
    (((hq.meas.comp measurable_prodMk_left).smul (A.meas T)).aestronglyMeasurable)
    (ae_of_all _ (column_bound A T q ω))

include hk ha in
omit [IsProbabilityMeasure P] in
theorem sourceVector_rep (hq : Density F P T q) :
    ∀ᵐ ω ∂P, ⇑(sourceVector A T q ω) =ᵐ[Clock.spaceTime T] averaged K T q ω := by
  let : SigmaFinite (box T univ) := box_sigma T univ
  filter_upwards [column_integrable A hq] with ω hi
  let V (p : (ℝ≥0 × ℝ) × ℝ × ℝ) := q (ω,p.1) * slab K T p.1 p.2
  have hm : Measurable V :=
    (hq.meas.comp (measurable_const.prodMk measurable_fst)).mul (slab_meas hk T)
  have h (z : ℝ≥0 × ℝ) :
      (fun p => V (z,p)) =ᵐ[volume] ⇑(q (ω,z) • A.atom T z.1 z.2) := by
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [ha T z.1 z.2] with p h
    simp only [V,Pi.smul_apply,smul_eq_mul,h]
  rw [spaceTime_eq]
  exact ae_restrict_of_ae (Parametric.integral_ae hi hm h).symm

omit m in
theorem sourceVector_norm {k : ℕ} {ω : Ω}
    (h : (∫⁻ z, ‖fee (q (ω,z))‖ₑ ∂box T univ) ≤ k) :
    ‖sourceVector A T q ω‖ ≤ heatNorm T * (k : ℝ) := by
  have hh : 0 ≤ heatNorm T := by unfold heatNorm; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hh (Nat.cast_nonneg _)),ofReal_norm,
    ENNReal.ofReal_mul hh,ENNReal.ofReal_natCast]
  unfold sourceVector
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hh]
  apply ENNReal.ofReal_le_ofReal
  refine (column_bound A T q ω z).trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ hh
  simp only [fee,Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _)

omit m in
theorem averaged_eq (T : ℝ≥0) (q : Emission Ω) (ω : Ω) :
    averaged K T q ω =ᵐ[Clock.spaceTime T] fun p =>
      ∫ z, q (ω,z) * K (lag z p.1) p.2 ∂box p.1.toNNReal univ := by
  rw [open_clock_strip]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
  have h : p.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hp.1.2.le
  have he : (box T univ).restrict {z : ℝ≥0 × ℝ | z.1 ≤ p.1.toNNReal} =
      box p.1.toNNReal univ := by
    rw [box,Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const),box]
    congr 1
    ext z
    exact ⟨fun e => ⟨⟨e.2.1.1,e.1⟩,e.2.2⟩,fun e => ⟨e.1.2,⟨e.1.1,e.1.2.trans h⟩,e.2⟩⟩
  rw [averaged,← he,← integral_indicator (measurableSet_le measurable_fst measurable_const)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (skip_time p.1.toNNReal)] with z hz
  have e : (z.1 : ℝ) < p.1 ↔ z.1 ≤ p.1.toNNReal := by
    have he' : z.1 < p.1.toNNReal ↔ z.1 ≤ p.1.toNNReal :=
      ⟨fun e => e.le,fun e => lt_of_le_of_ne e hz⟩
    rw [← he',← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.1.le]
  by_cases ht : z.1 ≤ p.1.toNNReal
  · rw [indicator_of_mem (show z ∈ {z : ℝ≥0 × ℝ | z.1 ≤ p.1.toNNReal} from ht)]
    simp only [slab,ite_eq_left (And.intro (e.mpr ht) hp.1.2)]
  rw [indicator_of_notMem (show z ∉ {z : ℝ≥0 × ℝ | z.1 ≤ p.1.toNNReal} from ht)]
  simp [slab,e,ht]

end Unified.DotTakeover.L44

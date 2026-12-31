import Unified.DotTakeover.WindowStop05
import Unified.DotTakeover.Boxed24

/-! A physical backward heat clock with pole at time 2, observed up to 1.
    The exact q-moment estimate concerns the original (uncapped) amplitude. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open ClockRoot HeatStart ShortInput05
namespace DS5.Physical
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u b : Paths.Field Ω}
  {a γ x D q L : ℝ} {δ t : ℝ≥0} {d : ClockRoot.Driver P F a} {c : Scheme a}
  {A : Restrict.Reader} {M : ℝ≥0∞} {J N : ℝ≥0 → Ω → Conv.Space}

open SHEUnified.Group24.Boxed (crest)
open Unified.Local18 (box)
def heatCap (L : ℝ) := (crest 2 / crest 128) * L

theorem heat_upper (hμ : μ ∈ Local18.box L) : evolve μ 2 0 ≤ heatCap L := by
  have hc : 0 < crest 128 := by unfold crest; positivity
  have hf : 0 ≤ crest 2 / crest 128 := by unfold crest; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hμ.2 hf)
  change (∫ z, heatKernel 2 (0-z) ∂μ.toMeasure) ≤ (crest 2 / crest 128) * (∫ z, heatKernel 128 z ∂μ.toMeasure)
  rw [← integral_const_mul]
  refine integral_mono (slice_integrable μ (by norm_num : (0:ℝ) < 2) 0)
    ((Local18.kernel_integrable μ (by norm_num : (0:ℝ) < 128)).const_mul _) ?_
  intro z
  change heatKernel 2 (0-z) ≤ (crest 2 / crest 128) * heatKernel 128 z
  rw [heatKernel,if_pos (by norm_num : (0:ℝ) < 2),heatKernel,if_pos (by norm_num : (0:ℝ) < 128)]
  change crest 2 * _ ≤ _ * (crest 128 * _)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ crest 2 by unfold crest; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg z]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem weighted_q (ha : 0 < a) (hq : 1 ≤ q) (hq' : q < a)
    (hδ : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hA : Restrict.Cut δ (w D x) A)
    (hb : Paths.PredictableField F.predictable b)
    (l : d.Integral Conv.basis δ (weighted A δ a b M) N) :
    (∫⁻ ω, ‖N δ ω‖ₑ ^ q ∂P) ≤ noiseConstant a q *
      (radius^q * (∫⁻ ω, budget δ a D x b M ω ∂P)^(q/a)) := by
  have hq0 := zero_lt_one.trans_le hq
  have hp := div_pos hq0 ha
  have hp' := (div_le_one ha).mpr hq'.le
  refine (terminal_moment hq hq' (weighted_pred A hb) l).trans ?_
  apply mul_le_mul_right
  refine le_trans ?_ (mul_le_mul_right (RootAux.prob_power hp hp' (budget_meas hb)) _)
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le radius_finite)]
  apply lintegral_mono
  intro ω
  refine (ENNReal.rpow_le_rpow (weighted_clock ha hδ hD hA hb ω) hp.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,← ENNReal.rpow_mul,mul_div_cancel₀ _ ha.ne']

def cap (a γ L : ℝ) := rate a γ (squareConstant a (a*γ)) *
  (1 + ENNReal.ofReal (heatCap L)^(a*γ))

def bound (a γ q L : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)^q * ((radius * ENNReal.ofReal (heatCap L))^q +
    noiseConstant a q * (radius^q * (cap a γ L)^(q/a)))

theorem bound_finite (had : RootAux.Admissible a γ) (hq : 0 < q) (L : ℝ) :
    bound a γ q L ≠ ∞ := by
  have ha := zero_lt_one.trans had.lower
  have hj := mul_pos ha had.pos
  have hj' := (mul_lt_of_lt_one_right ha had.sub).trans_le had.upper
  have hr := finite_rate had.pos.le had.sub hj' (square_finite hj.le a)
  have hc : cap a γ L ≠ ∞ := ENNReal.mul_ne_top hr (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,ENNReal.rpow_ne_top_of_nonneg hj.le ENNReal.ofReal_ne_top⟩)
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq.le
      (ENNReal.mul_ne_top radius_finite ENNReal.ofReal_ne_top),
      ENNReal.mul_ne_top (noise_finite _ _) (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hq.le radius_finite)
        (ENNReal.rpow_ne_top_of_nonneg (div_pos hq ha).le hc))⟩)

theorem full_clock (h : SchemePath d c γ μ X u) (hμ : μ ∈ Local18.box L) :
    energy P 1 a γ 2 0 c u ≤ cap a γ L := by
  have had := path_range h
  have hj := mul_pos (zero_lt_one.trans had.lower) had.pos
  have he := (short_regularized_clock h (δ:=1) zero_lt_one le_rfl
    (D:=2) (by norm_num) (by norm_num) 0).2
  rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at he
  exact he.trans (mul_le_mul_right (add_le_add le_rfl
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (heat_upper hμ)) hj.le)) _)

theorem thermal (h : SchemePath d c γ μ X u) (hμ : μ ∈ Local18.box L)
    (hq : 1 ≤ q) (hq' : q < a) :
    (∫⁻ ω, heatEnergy 2 0 u 1 ω ^ (q/2) ∂P) ≤ bound a γ q L := by
  have had := path_range h
  have ha := zero_lt_one.trans had.lower
  have hq0 := zero_lt_one.trans_le hq
  let b := amplitude c γ u
  obtain ⟨hu,hf,J,j,hr⟩ := ClockRoot.original h.original_equation05 1
  have hb := amplitude_pred c γ hu
  have hD : 1+((1:ℝ≥0):ℝ) ≤ 2 := by norm_num
  obtain ⟨A,hA⟩ := Restrict.make_cut 1 (w 2 0) (w_meas 2 0) (bounded_strip hD 0 le_rfl)
  have hstart := (weighted_start le_rfl hD hA μ).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (heat_upper hμ)) _)
  have hh : ∀ᵐ ω ∂P, hit 1 a b ∞ ω = 1 := hf.mono fun ω hω =>
    RootAux.first_top (accrued_mono _ _ _) hω.lt_top
  have he : (∫⁻ ω, budget 1 a 2 0 b ∞ ω ∂P) ≤ cap a γ L := by
    refine le_trans ?_ (full_clock h hμ)
    apply lintegral_mono_ae
    filter_upwards [hh] with ω hw
    rw [budget,hw]
    exact le_rfl
  have hb' : cap a γ L ≠ ∞ := by
    have hj := mul_pos ha had.pos
    have hj' := (mul_lt_of_lt_one_right ha had.sub).trans_le had.upper
    exact ENNReal.mul_ne_top (finite_rate had.pos.le had.sub hj' (square_finite hj.le a))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.rpow_ne_top_of_nonneg hj.le ENNReal.ofReal_ne_top⟩)
  have hk : ∀ᵐ ω ∂P, Tail.clock a 0 1 (weighted A 1 a b ∞) ω ≠ ∞ := by
    filter_upwards [ae_lt_top (budget_meas hb) (ne_top_of_le_ne_top hb' he)] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le radius_finite)
      hω.ne) (weighted_clock ha le_rfl hD hA hb ω)
  obtain ⟨N,l⟩ := realize d (weighted_pred A hb) hk
  have hv := weighted_norm hr (weighted_agreement hD hA hb hf hk j l μ)
  have hn := weighted_q ha hq hq' le_rfl hD hA hb l
  refine le_trans (b:=∫⁻ ω, (2:ℝ≥0∞)^q *
      ((radius * ENNReal.ofReal (heatCap L))^q + ‖N 1 ω‖ₑ^q) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hh,hv] with ω hw hv'
    rw [hw] at hv'
    rw [show q/2 = (1/2:ℝ)*q by ring,ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow (hv'.trans (add_le_add hstart le_rfl)) hq0.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq0.le)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (by norm_num)),
    lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact mul_le_mul_right (add_le_add le_rfl (hn.trans (mul_le_mul_right (mul_le_mul_right
    (ENNReal.rpow_le_rpow he (div_pos hq0 ha).le) _) _))) _

#print axioms thermal
#print axioms bound_finite
end DS5.Physical

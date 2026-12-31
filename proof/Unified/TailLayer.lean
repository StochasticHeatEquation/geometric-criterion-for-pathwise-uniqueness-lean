import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}


theorem layer_strict {Z : Ω → ℝ≥0∞} (hz : Measurable Z) :
    (∫⁻ ω, Z ω ∂P) = ∫⁻ t in Ioi (0:ℝ), P {ω | ENNReal.ofReal t < Z ω} := by
  rw [lintegral_eq_lintegral_measure_ofReal_le P hz.aemeasurable]
  apply lintegral_congr_ae
  have he : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ENNReal.toReal ''
      {x | P {ω | x ≤ Z ω} ≠ P {ω | x < Z ω}} := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using
      ((countable_meas_le_ne_meas_lt P Z).image ENNReal.toReal).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae he] with t ht h
  by_contra hn
  exact h ⟨_,hn,ENNReal.toReal_ofReal (le_of_lt ht)⟩

private theorem scaled_le {X Y Z : Ω → ℝ≥0∞} (hx : Measurable X) (hy : Measurable Y)
    (hz : Measurable Z) {c : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 < t → P {ω | ENNReal.ofReal t < X ω} ≤
      P {ω | ENNReal.ofReal t ≤ Y ω} + c * P {ω | ENNReal.ofReal t ≤ Z ω}) :
    (∫⁻ ω, X ω ∂P) ≤ (∫⁻ ω, Y ω ∂P) + c * ∫⁻ ω, Z ω ∂P := by
  have hm (f : Ω → ℝ≥0∞) : Measurable (fun t : ℝ => P {ω | ENNReal.ofReal t ≤ f ω}) :=
    Antitone.measurable fun _ _ htt => measure_mono fun _ hω => (ENNReal.ofReal_le_ofReal htt).trans hω
  rw [layer_strict hx,lintegral_eq_lintegral_measure_ofReal_le P hy.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le P hz.aemeasurable,
    ← lintegral_const_mul _ (hm Z), ← lintegral_add_left (hm Y)]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono h)

private theorem absorb {A B c : ℝ≥0∞} (ha : A ≠ ∞) (hc : 2*c ≤ 1)
    (h : A ≤ B + c*A) : A ≤ 2*B := by
  apply ENNReal.le_of_add_le_add_left ha
  calc
    A + A = 2*A := (two_mul _).symm
    _ ≤ 2*(B + c*A) := mul_le_mul_right h _
    _ = 2*c*A + 2*B := by rw [mul_add,mul_assoc,add_comm]
    _ ≤ A + 2*B := add_le_add_left (mul_le_of_le_one_left' hc) _

private def delta (q : ℝ) := 1 / (4 * (2:ℝ)^q)
def gaussConst (q : ℝ) := 2 * (2 / delta q)^q

private theorem small (q : ℝ) (hq : 0 ≤ q) :
    2 * (ENNReal.ofReal (4*delta q^2) * ENNReal.ofReal ((2:ℝ)^q)) ≤ 1 := by
  have he := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hq
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_le_one]
  unfold delta
  field_simp
  nlinarith

private theorem scale {q t k l : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hk : 0 < k) (he : k*l = t^q⁻¹) {x : ℝ≥0∞} (hx : ENNReal.ofReal l ≤ x) :
    ENNReal.ofReal t ≤ ENNReal.ofReal (k^q) * x^q := by
  have hp := ENNReal.rpow_le_rpow (mul_le_mul_right hx (ENNReal.ofReal k)) hq.le
  rwa [← ENNReal.ofReal_mul hk.le,he, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
    Real.rpow_inv_rpow ht.le hq.ne',ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_nonneg hk.le hq.le] at hp

private theorem threshold {q t : ℝ} (hq : 0 < q) (ht : 0 < t) {x : ℝ≥0∞}
    (hx : ENNReal.ofReal t < x^q) : ENNReal.ofReal (t^q⁻¹) < x := by
  rwa [← ENNReal.rpow_lt_rpow_iff hq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, Real.rpow_inv_rpow ht.le hq.ne']

variable [IsFiniteMeasure P]

private theorem trunc {X Y : Ω → ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q)
    (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ l δ : ℝ, 0<l → 0<δ → P {ω | ENNReal.ofReal (2*l) < X ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < Y ω} + ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ X ω})
    (n : ℕ) : (∫⁻ ω, min (n:ℝ≥0∞) (X ω ^ q) ∂P) ≤
      ENNReal.ofReal (gaussConst q) * ∫⁻ ω, Y ω ^ q ∂P := by
  let U := fun ω => min (n:ℝ≥0∞) (X ω ^ q)
  let a := ENNReal.ofReal ((2:ℝ)^q)
  let b := ENNReal.ofReal ((2/delta q)^q)
  let c := ENNReal.ofReal (4*delta q^2)
  have hu : Measurable U := measurable_const.min (hx.pow_const _)
  have hq' : 0 < q := by linarith
  have hd : 0 < delta q := by unfold delta; positivity
  have hf : (∫⁻ ω, U ω ∂P) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun ω => min_le_left (n:ℝ≥0∞) (X ω ^ q))) ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top ..)
  have hi : (∫⁻ ω, U ω ∂P) ≤ (∫⁻ ω, b * Y ω ^ q ∂P) + c * ∫⁻ ω, a * U ω ∂P := by
    apply scaled_le hu (measurable_const.mul (hy.pow_const _)) (measurable_const.mul hu)
    intro t ht
    by_cases hn : ENNReal.ofReal t < n
    · let l := t^q⁻¹ / 2
      have hl : 0 < l := by unfold l; positivity
      have he : 2*l = t^q⁻¹ := by unfold l; ring
      refine le_trans (measure_mono ?_) ((h l (delta q) hl hd).trans
        (add_le_add (measure_mono ?_) (mul_le_mul_right (measure_mono ?_) _)))
      · intro ω hω
        change ENNReal.ofReal (2*l) < X ω
        rw [he]
        exact threshold hq' ht (lt_min_iff.mp hω).2
      · intro ω hω
        exact scale hq' ht (show 0 < 2 / delta q by positivity)
          (by field_simp; simpa only [one_div] using he) (le_of_lt hω)
      · intro ω hω
        change ENNReal.ofReal t ≤ a * min (n:ℝ≥0∞) (X ω ^ q)
        have ha : 1 ≤ a := ENNReal.one_le_ofReal.mpr (Real.one_le_rpow (by norm_num) hq'.le)
        rcases le_total (n:ℝ≥0∞) (X ω ^ q) with hu' | hu'
        · rw [min_eq_left hu']
          exact hn.le.trans (le_mul_of_one_le_left' ha)
        · rw [min_eq_right hu']
          exact scale hq' ht (by norm_num : (0:ℝ)<2) he hω
    · have he : {ω | ENNReal.ofReal t < U ω} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => hn (lt_min_iff.mp hω).1
      rw [he,measure_empty]
      exact bot_le
  rw [lintegral_const_mul b (hy.pow_const _),lintegral_const_mul a hu,← mul_assoc] at hi
  rw [gaussConst,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat, mul_assoc]
  exact absorb hf (small q hq'.le) hi

/-- Absorption for arbitrary real moments. The argument only cancels finite truncated integrals. -/
theorem good_lambda {X Y : Ω → ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q)
    (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ l δ : ℝ, 0<l → 0<δ → P {ω | ENNReal.ofReal (2*l) < X ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < Y ω} + ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ X ω}) :
    (∫⁻ ω, X ω ^ q ∂P) ≤ ENNReal.ofReal (gaussConst q) * ∫⁻ ω, Y ω ^ q ∂P := by
  let U := fun (n : ℕ) ω => min (n:ℝ≥0∞) (X ω ^ q)
  have he (ω : Ω) : X ω ^ q = ⨆ n, U n ω := by
    convert inf_iSup_eq (X ω ^ q) (fun n : ℕ => (n:ℝ≥0∞)) using 1
    · simp [ENNReal.iSup_natCast]
    · simp [U,min_comm]
  have hm : Monotone U := fun _ _ h' _ => min_le_min (Nat.cast_le.mpr h') le_rfl
  rw [show (fun ω => X ω ^ q) = (fun ω => ⨆ n, U n ω) from funext he,
    lintegral_iSup (fun _ => measurable_const.min (hx.pow_const _)) hm]
  exact iSup_le (trunc hq hx hy h)


private theorem upper {w b : ℝ} (hw : 0 < w) (hb : 1 < b) :
    (∫⁻ t in Ioi w, ENNReal.ofReal (w^b) / ENNReal.ofReal (t^b)) =
      ENNReal.ofReal ((b-1)⁻¹ * w) := by
  have hp : -b < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hp hw).const_mul (w^b)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi w)] (fun t => w^b * t^(-b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := hw.trans ht
    change 0 ≤ w^b * t^(-b)
    positivity
  calc
    _ = ∫⁻ t in Ioi w, ENNReal.ofReal (w^b * t^(-b)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hw.trans ht
      rw [Real.rpow_neg ht'.le, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul,
        integral_Ioi_rpow_of_lt hp hw]
      congr 1
      rw [← mul_div_assoc,mul_neg,← Real.rpow_add hw, show b + (-b + 1) = 1 by ring,Real.rpow_one]
      rw [show -b + 1 = -(b-1) by ring,neg_div_neg_eq,div_eq_inv_mul]


private theorem stable_inner {b : ℝ} (hb : 1 < b) (w : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), min 1 (w^b / ENNReal.ofReal (t^b))) ≤
      ENNReal.ofReal (1+(b-1)⁻¹) * w := by
  have hp : 0 < b := by linarith
  have hd : 0 < b-1 := by linarith
  by_cases htop : w = ∞
  · rw [htop,ENNReal.mul_top (by positivity)]
    exact le_top
  by_cases hz : w = 0
  · simp [hz,ENNReal.zero_rpow_of_pos hp]
  have hw := ENNReal.toReal_pos hz htop
  have hw' : w^b = ENNReal.ofReal (w.toReal^b) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hw.le hp.le,ENNReal.ofReal_toReal htop]
  rw [hw',← Ioc_union_Ioi_eq_Ioi hw.le]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (lintegral_mono (fun t => min_le_left (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))
    (lintegral_mono (fun t => min_le_right (1:ℝ≥0∞)
      (ENNReal.ofReal (w.toReal^b) / ENNReal.ofReal (t^b))))).trans_eq ?_
  rw [setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero,upper hw hb,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,add_mul,one_mul]

def stableConst (C a q : ℝ) := C * (1+(a/q-1)⁻¹)

/-- Integrate the stable tail estimate for any real moment strictly below the index. -/
theorem stable_tail {X A : Ω → ℝ≥0∞} {C a q : ℝ} (hq : 1 ≤ q) (ha : q < a)
    (hx : Measurable X) (hA : Measurable A)
    (h : ∀ l : ℝ, 0 < l → P {ω | ENNReal.ofReal l < X ω} ≤
      ENNReal.ofReal C * ∫⁻ ω, min 1 (A ω / ENNReal.ofReal (l^a)) ∂P) :
    (∫⁻ ω, X ω ^ q ∂P) ≤ ENNReal.ofReal (stableConst C a q) * ∫⁻ ω, A ω ^ (q/a) ∂P := by
  have hq' : 0 < q := by linarith
  have ha' := hq'.trans ha
  have hb : 1 < a/q := (one_lt_div hq').mpr ha
  let F (t : ℝ) (ω : Ω) := min 1 (A ω / ENNReal.ofReal (t^(a/q)))
  have hm : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    exact measurable_const.min ((hA.comp measurable_snd).div
      (measurable_fst.pow_const _).ennreal_ofReal)
  rw [layer_strict (hx.pow_const _)]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal C * ∫⁻ ω, F t ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have hl := h (t^q⁻¹) (by positivity)
      rw [← Real.rpow_mul ht'.le,show q⁻¹*a = a/q by ring] at hl
      exact (measure_mono fun _ he => threshold hq' ht' he).trans hl
    _ ≤ _ := by
      have hd : 0 < a/q-1 := by linarith
      rw [lintegral_const_mul _ hm.lintegral_prod_right,
        lintegral_lintegral_swap hm.aemeasurable,stableConst,
        ENNReal.ofReal_mul' (by positivity),mul_assoc,
        ← lintegral_const_mul _ (hA.pow_const _)]
      refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
      have he := stable_inner hb (A ω ^ (q/a))
      rw [← ENNReal.rpow_mul,show q/a*(a/q) = 1 by field_simp,ENNReal.rpow_one] at he
      exact he

end Unified.Tail

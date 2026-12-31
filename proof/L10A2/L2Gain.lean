import L10A2.L2Reverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

open Topology

theorem pos_step [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b)
    (hc : Range r b) (hm : Measurable u) (hu : MemLp u 2 (strip T))
    (h : Testing D M T r b u) (hf : BTest f) (hi : Integrable f (strip T))
    (hn : ∀ p, 0 ≤ f p) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) :
    act T (fun p => ‖u p‖) f ≤ ((times T).real univ * M.real univ) * B +
      act T (fun p => ‖u p‖) (pushTest D r T f) := by
  let g := fun p => if 0 ≤ u p then f p else -f p
  have hg (p : Pt) : ‖g p‖ = f p := by
    by_cases hx : 0 ≤ u p <;> simp [g,hx,Real.norm_of_nonneg (hn p)]
  have hg' (p : Pt) : ‖g p‖ ≤ B :=
    (hg p).trans_le ((le_abs_self _).trans (hB p))
  have hg₁ : BTest g := ⟨Measurable.ite (measurableSet_le measurable_const hm) hf.1 hf.1.neg,
    B,hg'⟩
  have hg₂ : Integrable g (strip T) := hi.mono' hg₁.1.aestronglyMeasurable
    (ae_of_all _ fun p => (hg p).le)
  have he : act T (fun p => ‖u p‖) f = act T u g := by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : 0 ≤ u p
    · simp [g,hp,Real.norm_of_nonneg hp]
    simp [g,hp,Real.norm_of_nonpos (le_of_not_ge hp)]
  rw [he,h g hg₁ hg₂,rhs]
  apply add_le_add
  · have hbd (p : Pt) : ‖back D r T g p‖ ≤ B * (times T).real univ := by
      rw [back_time D hr T hg₁ p]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun s =>
        test_bound D hr s p (cut_bt hg₁ s).1 (fun y => hg' (s,y)))
    exact (le_abs_self _).trans ((norm_integral_le_of_norm_le_const
      (μ := M) (ae_of_all _ hbd)).trans_eq (by ring))
  apply integral_mono
    (pair_integrable (weight_mem r hb hu) (back_bt D hr T hg₁)
      (back_integrable D hr hg₁ hg₂))
    (pair_integrable hu.norm (push_bt D hr T hf) (push_int D hr hf hi))
  intro q
  have hbg : ‖back D r T g q‖ ≤ back D r T f q := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with p
    rw [norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _),hg]
  change weight r b u q * back D r T g q ≤ ‖u q‖ * (r * back D r T f q)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,norm_mul,weight,norm_mul,Real.norm_of_nonneg
    (sub_nonneg.mpr (hc q).2),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sub_le_self _ (hc q).1) hbg (norm_nonneg _) hr) (norm_nonneg _)

theorem tail_bound (hu : MemLp u 2 (strip T)) (hf : BTest f) (hi : Integrable f (strip T))
    (hn : ∀ p, 0 ≤ f p) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) :
    act T (fun p => ‖u p‖) f ≤ (∫ p, u p ^ 2 ∂strip T) + B * ∫ p, f p ∂strip T := by
  rw [← integral_const_mul,← integral_add hu.integrable_sq (hi.const_mul B)]
  apply integral_mono (pair_integrable hu.norm hf hi) (hu.integrable_sq.add (hi.const_mul B))
  intro p
  have hle : f p ≤ B := (le_abs_self _).trans (hB p)
  change ‖u p‖ * f p ≤ u p ^ 2 + B * f p
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|u p| - f p),sq_abs (u p),mul_le_mul_of_nonneg_right hle (hn p)]

def constant (M : Measure Pt) (T : ℝ≥0) (r : ℝ) :=
  ((times T).real univ * M.real univ) / (1 - rate r T)

theorem const_balance (M : Measure Pt) (T : ℝ≥0) (r : ℝ) :
    (times T).real univ * M.real univ + constant M T r * rate r T = constant M T r := by
  have h := sub_pos.mpr (rate_lt r T)
  have e : constant M T r * (1 - rate r T) = (times T).real univ * M.real univ :=
    div_mul_cancel₀ _ h.ne'
  linarith only [e]

theorem gain_n [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b) (hc : Range r b)
    (hm : Measurable u) (hu : MemLp u 2 (strip T)) (h : Testing D M T r b u)
    (n : ℕ) (hf : BTest f) (hi : Integrable f (strip T))
    (hn : ∀ p, 0 ≤ f p) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) :
    act T (fun p => ‖u p‖) f ≤ constant M T r * B + (∫ p, u p ^ 2 ∂strip T) +
      (rate r T)^n * B * ∫ p, f p ∂strip T := by
  have hz : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  induction n generalizing f B with
  | zero =>
    have hC : 0 ≤ constant M T r :=
      div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sub_pos.mpr (rate_lt r T)).le
    rw [pow_zero,one_mul]
    exact (tail_bound hu hf hi hn hB).trans
      (add_le_add (le_add_of_nonneg_left (mul_nonneg hC hz)) le_rfl)
  | succ n ih =>
    have hr0 := rate_nn hr T
    have he := ih (push_bt D hr T hf) (push_int D hr hf hi) (push_nn D hr T hn)
      (push_bound D hr T hB) (mul_nonneg hr0 hz)
    refine (pos_step hr hb hc hm hu h hf hi hn hB).trans
      ((add_le_add le_rfl he).trans ?_)
    have hx := mul_le_mul_of_nonneg_left (push_mass D hr hf hi hn)
      (mul_nonneg (pow_nonneg hr0 n) (mul_nonneg hr0 hz))
    rw [pow_succ]
    linarith only [hx,congrArg (· * B) (const_balance M T r)]

theorem gain [IsFiniteMeasure M] (hr : 0 ≤ r) (hb : BTest b) (hc : Range r b)
    (hm : Measurable u) (hu : MemLp u 2 (strip T)) (h : Testing D M T r b u) :
    Integrable u (strip T) := by
  have ha : AECover (strip T) atTop (spanningSets (strip T)) := by
    constructor
    · apply ae_of_all
      intro p
      obtain ⟨n,hn⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets (strip T)) p
      exact (eventually_ge_atTop n).mono fun _ he => monotone_spanningSets _ he hn
    · exact measurableSet_spanningSets _
  apply ha.integrable_of_integral_norm_bounded
    (constant M T r * 1 + (∫ p, u p ^ 2 ∂strip T))
  · intro i
    have : IsFiniteMeasure ((strip T).restrict (spanningSets (strip T) i)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top _ _).ne
    exact (hu.mono_measure Measure.restrict_le_self).integrable one_le_two
  apply Eventually.of_forall
  intro i
  let s := spanningSets (strip T) i
  let χ := s.indicator (fun _ : Pt => (1:ℝ))
  have hs : MeasurableSet s := measurableSet_spanningSets _ _
  have hx (p : Pt) : 0 ≤ χ p ∧ ‖χ p‖ ≤ 1 := by
    by_cases hp : p ∈ s <;> simp [χ,hp]
  have ht : BTest χ := ⟨measurable_const.indicator hs,1,fun p => (hx p).2⟩
  have hi : Integrable χ (strip T) := (integrable_indicator_iff hs).mpr
    (integrableOn_const (measure_spanningSets_lt_top _ _).ne)
  have he : (∫ p in s, ‖u p‖ ∂strip T) = act T (fun p => ‖u p‖) χ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ s <;> simp [χ,hp]
  rw [he]
  have htend := ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nn hr T)
    (rate_lt r T)).mul_const 1).mul_const (∫ p, χ p ∂strip T)
  have hlim := tendsto_const_nhds (x := constant M T r * 1 + (∫ p, u p ^ 2 ∂strip T)) |>.add htend
  rw [zero_mul,zero_mul,add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
    gain_n hr hb hc hm hu h n ht hi (fun p => (hx p).1) (fun p => (hx p).2))

end Unified.Theory11.BandClosure.A2
end

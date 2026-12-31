import Unified.DotTakeover.Group13BackVersion

/- The original conditional heat projection gives the martingale identity
   below one. Pass to one by dominated convergence on the actual event.
   After one the process is constant. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

open Unified.Shift
open Unified.Local18.Reuse17.Physical (heatProjection)
open Unified.Local18.Backward.Pinned (approach)
variable [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}

theorem before_event (h : heatProjection P F X) (v : Version P F X μ x H)
    {s t : ℝ≥0} (hs : s ≤ t) (ht : t < 1) {G : Set Ω} (hG : MeasurableSet[F s] G) :
    (∫ w in G, H s w ∂P) = ∫ w in G, H t w ∂P := by
  rcases hs.eq_or_lt with rfl|hlt
  · rfl
  have hr : (t:ℝ) < 1 := by exact_mod_cast ht
  have he := h s ((t:ℝ)-s) (1-(t:ℝ)) x s.val_nonneg
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)) (sub_pos.mpr hr)
  rw [show (s:ℝ) + ((t:ℝ)-s) = t by ring,Real.toNNReal_coe,Real.toNNReal_coe,
    show (t:ℝ)-s+(1-(t:ℝ)) = 1-(s:ℝ) by ring] at he
  obtain ⟨hi,hq⟩ := he
  have hs' : H s =ᵐ[P] start X x s := v.agrees.mono fun _ hw => hw s (hlt.trans ht)
  have ht' : H t =ᵐ[P] start X x t := v.agrees.mono fun _ hw => hw t ht
  exact (integral_congr_ae (ae_restrict_of_ae (hs'.trans hq.symm))).trans
    ((setIntegral_condExp (F.le s) hi hG).trans (integral_congr_ae (ae_restrict_of_ae ht'.symm)))

theorem martingale (h : heatProjection P F X) (v : Version P F X μ x H)
    {q : ℝ} (d : Unified.Local18.Backward.Data F P H q) :
    Martingale H F P := by
  have hm := Unified.Local18.Backward.peak_int d
  have ha : StronglyAdapted F H := fun t => (v.adapted t).stronglyMeasurable
  have hs (t : ℝ≥0) : AEStronglyMeasurable (H t) P :=
    ((ha t).mono (F.le t)).aestronglyMeasurable
  have hb (t : ℝ≥0) (w : Ω) : ‖H t w‖ ≤ (peak (size H) 1 w).toReal := by
    rw [Real.norm_of_nonneg (v.positive t w)]
    rcases le_total t 1 with ht|ht
    · exact Unified.Local18.Backward.peak_read d ht w
    rw [v.stopped _ ht]
    exact Unified.Local18.Backward.peak_read d le_rfl w
  have hi (t : ℝ≥0) : Integrable (H t) P :=
    hm.mono' (hs t) (ae_of_all P (hb t))
  refine ⟨ha,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro G hG _
  rcases lt_or_ge t 1 with ht|ht
  · exact before_event h v hst ht hG
  rw [v.stopped _ ht]
  rcases lt_or_ge s 1 with hs'|hs'
  · obtain ⟨z,hz,hz'⟩ := approach (T := (1:ℝ≥0)) zero_lt_one
    have hl : Tendsto (fun n => ∫ w in G, H (z n) w ∂P) atTop (𝓝 (∫ w in G, H 1 w ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun w => (peak (size H) 1 w).toReal)
        (fun n => (hi (z n)).integrableOn.aestronglyMeasurable) hm.integrableOn
        (fun n => ae_of_all _ (hb (z n))) (ae_of_all _ fun w => (v.left w).comp hz')
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    filter_upwards [(hz'.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hs')] with n hn
    exact before_event h v (show s < z n from hn).le (hz n) hG
  rw [v.stopped _ hs']

-- The strict-q lemma in TailGrid is used to get an integrable dominator.
-- The same elementary peak estimate, copied with the weak endpoint,
-- also supplies the requested first maximal moment.
theorem moment_all {a q : ℝ} {K : ℝ≥0∞} (hi : H 0 =ᵐ[P] fun _ => a) (hq : 1 ≤ q)
    (hg : 0 < γ) (hk : K ≠ ∞)
    (e : P⁻[fun ω => maximum 0 1 H ω ^ q | F 0] ≤ᵐ[P]
      fun ω => K * (1 + ‖H 0 ω‖ₑ^(q*γ))) :
    (∫⁻ ω, peak (size H) 1 ω ^ q ∂P) < ∞ := by
  have p := zero_lt_one.trans_le hq
  have w : (∫⁻ ω, maximum 0 1 H ω ^ q ∂P) < ∞ := by
    rw [← lintegral_condLExp (F.le 0) P (fun ω => maximum 0 1 H ω ^ q)]
    refine lt_of_le_of_lt (lintegral_mono_ae
      (g := fun _ => K * (1 + ‖a‖ₑ^(q*γ))) ?_) ?_
    · filter_upwards [hi,e] with ω hw he
      simpa only [hw] using he
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top hk.lt_top (ENNReal.add_lt_top.mpr ⟨by simp,
      ENNReal.rpow_lt_top_of_nonneg (mul_pos p hg).le (by finiteness)⟩)
  have b (ω : Ω) : peak (size H) 1 ω ≤ ‖H 0 ω‖ₑ + maximum 0 1 H ω := by
    refine iSup₂_le fun s hs => ?_
    have ht : ‖H s ω - H 0 ω‖ₑ ≤ maximum 0 1 H ω :=
      le_iSup₂_of_le (s:ℝ) ⟨by simp,NNReal.coe_le_coe.mpr hs⟩ (by simp)
    change ‖H s ω‖ₑ ≤ _
    simpa only [show H 0 ω + (H s ω - H 0 ω) = H s ω by abel] using (eNorm_add_le (H 0 ω) (H s ω - H 0 ω)).trans
      (add_le_add le_rfl ht)
  refine lt_of_le_of_lt (lintegral_mono_ae
    (g := fun ω => (2:ℝ≥0∞)^q * (‖a‖ₑ^q + maximum 0 1 H ω ^ q)) ?_) ?_
  · filter_upwards [hi] with ω hw
    simpa only [hw] using (ENNReal.rpow_le_rpow (b ω) p.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ p.le)
  have tf := ENNReal.rpow_lt_top_of_nonneg p.le (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  rw [lintegral_const_mul' _ _ tf.ne,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one]
  exact ENNReal.mul_lt_top tf (ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg p.le (by finiteness),w⟩)


def factor (a : ℝ) : ℝ → ℝ≥0∞ :=
  if h : 1 < a ∧ a < 2 then poissonConstant ⟨a,h⟩ else gaussianConstant

def constant (a γ q : ℝ) : ℝ≥0∞ := cost a γ (factor a) q

theorem factor_finite (a q : ℝ) : factor a q ≠ ∞ := by
  unfold factor
  split <;> exact ENNReal.ofReal_ne_top

structure Result (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (μ : FiniteMeasure ℝ) (a γ x : ℝ) (H : ℝ≥0 → Ω → ℝ) : Prop where
  version : Version P F X μ x H
  martingale : Martingale H F P
  maximal : ∀ q : ℝ, 1 ≤ q → q < a →
    constant a γ q ≠ ∞ ∧
    (∀ r : ℝ≥0, r < 1 → AtCut P F H γ q (constant a γ q) r) ∧
    (∫⁻ w, peak (size H) 1 w ^ q ∂P) < ∞

theorem close (data : Paths.WeakData P F a μ X u)
    (h : heatProjection P F X) (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1)
    (all : ∀ r : ℝ≥0, r < 1 → ∃ N, Scalar P F X a γ x r (factor a) N) :
    ∃ H, Result P F X μ a γ x H := by
  obtain ⟨N,hN⟩ := all 0 zero_lt_one
  let H := extension μ x N
  have v : Version P F X μ x H := make_version data hN
  have hf : ∀ q, constant a γ q ≠ ∞ := cost_finite ha ha' hg hg' (factor_finite a)
  have hg₀ : 0 < γ := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  have hb (q : ℝ) (hq : 1 ≤ q) (hqa : q < a) (r : ℝ≥0) (hr : r < 1) :
      AtCut P F H γ q (constant a γ q) r :=
    transfer data v (all r hr).choose_spec hr hq hqa
  obtain ⟨p,hp,hpa⟩ := exists_between ha
  have hd : Unified.Local18.Backward.Data F P H p :=
    ⟨v.adapted,v.cadlag,fun t _ => v.positive t,hp,
      Unified.Local18.Backward.moment_from_origin (F := F) (γ := γ) v.initial hp hg₀
        (hf p) (hb p hp.le hpa 0 zero_lt_one)⟩
  refine ⟨H,v,martingale h v hd,fun q hq hqa => ⟨hf q,hb q hq hqa,?_⟩⟩
  exact moment_all (F := F) (γ := γ) v.initial hq hg₀ (hf q) (hb q hq hqa 0 zero_lt_one)

variable [F.IsComplete P] [F.IsRightContinuous] {d : Driver P F a} {c : Scheme a}

/-- backward-conditional-clock-proof, both coefficients and both noises. -/
theorem backward_conditional_clock (path : Local16.SchemePath d c γ μ X u) (x : ℝ) :
    ∃ H, Result P F X μ a γ x H := by
  obtain ⟨mild,bounds,_⟩ := Theory15.regularized_mild_bounds path (le_refl μ.mass)
  have hp := bounds.heat.projection
  cases d with
  | white Z =>
    change SHEClosed.Actual.Tight.Series.WhitePath Z c γ μ X u at path
    have he : WhiteEquation Z c γ μ X u := ⟨path.data,path.equation⟩
    refine close path.data hp (by norm_num) le_rfl path.range.1 path.range.2 ?_
    intro r hr
    rw [factor,dif_neg (by norm_num : ¬ (1 < (2:ℝ) ∧ (2:ℝ) < 2))]
    exact white_scalar path.data (Gaussian.root_input Z he) mild path.range.1 path.range.2 x hr
  | @marked δ D =>
    change SHEClosed.Actual.Tight.Series.MarkedPath D c γ μ X u at path
    have he : MarkedEquation D c γ μ X u := ⟨path.data,path.equation⟩
    refine close path.data hp δ.property.1 δ.property.2.le path.range.1 path.range.2 ?_
    intro r hr
    rw [factor,dif_pos (show 1 < δ.val ∧ δ.val < 2 from δ.property)]
    exact jump_scalar path.data (Stable.root_input he) mild path.range.1 path.range.2 x hr

end Group13.Back
#check Group13.Back.backward_conditional_clock
#print Group13.Back.Result
#print Group13.Back.Version
#print Group13.Back.AtCut
#print axioms Group13.Back.martingale
#print axioms Group13.Back.backward_conditional_clock

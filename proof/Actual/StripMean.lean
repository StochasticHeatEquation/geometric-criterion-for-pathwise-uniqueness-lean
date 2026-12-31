import Actual.StripEquation
import Actual.EndpointMean
import SHEClosed.Conditional.MarkedClock
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

theorem _root_.SHEClosed.Actual.Limit.Admissible.range (h : Admissible a γ) : γ ∈ Icc (0:ℝ) 1 :=
  ⟨h.pos.le,h.sub.le⟩

def V (v : Paths.Field Ω) : Conditional.Field Ω :=
  fun ω z => ENNReal.ofReal (PathSpace.value (slices v ω) z)

theorem V_meas (hv : Paths.PredictableField F.predictable v) :
    Measurable (Function.uncurry (V v)) :=
  (NNReal.continuous_coe.measurable.comp (SHEClosed.Weighted.field_measurable F hv)).ennreal_ofReal

theorem heat_eq (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ENNReal.ofReal (HeatStart.evolve μ t x) = Conditional.heat μ t x := by
  rw [HeatStart.evolve,ofReal_integral_eq_lintegral_ofReal (HeatStart.slice_integrable μ ht x)
    (ae_of_all _ fun _ => heatKernel_nonneg ..)]
  apply lintegral_congr
  intro y
  rw [← neg_sub y x,heatKernel_neg,heatKernel_sub_eq_gaussianPDFReal ht]
  have he : (NNReal.mk t ht.le : ℝ≥0) = t.toNNReal := NNReal.eq (Real.coe_toNNReal _ ht.le).symm
  rw [← he]
  rfl

theorem strip_box (T : ℕ) : Clock.spaceTime T = box T := by
  unfold Clock.spaceTime box
  push_cast
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=(T:ℝ)) (μ:=volume))]

theorem indicator_lint {S : Set Plane} (hs : MeasurableSet S) (hf : Clock.spaceTime T S ≠ ∞)
    (x : H T) {f : Plane → ℝ} (he : (x : Plane → ℝ) =ᵐ[Clock.spaceTime T] f)
    (hn : ∀ z, 0 ≤ f z) :
    0 ≤ ⟪indicatorConstLp 2 hs hf (1:ℝ),x⟫ ∧
    ENNReal.ofReal ⟪indicatorConstLp 2 hs hf (1:ℝ),x⟫ = ∫⁻ z in S, ENNReal.ofReal (f z) ∂Clock.spaceTime T := by
  let : IsFiniteMeasure ((Clock.spaceTime T).restrict S) := ⟨by simpa using hf.lt_top⟩
  have hi := ((Lp.memLp x).mono_measure (Measure.restrict_le_self (s:=S))).integrable (by norm_num)
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [Real.inner_apply,one_mul]
  rw [integral_congr_ae (ae_restrict_of_ae he)]
  exact ⟨integral_nonneg hn,ofReal_integral_eq_lintegral_ofReal (hi.congr (ae_restrict_of_ae he))
    (ae_of_all _ hn)⟩

open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range

theorem stage_center (w : H T) :
    (fun ω => ⟪w,X T uₖ ω - deterministic T μ hk⟫) =ᵐ[P]
      D.value (lift (weight L) (part b γ (test w) (slices uₖ) k)) (T+1:ℕ) := by
  have he := stage_pair D L μ b hk h.range w
  filter_upwards [he] with ω hh
  exact hh.trans (congrFun (pre_eq D L b γ (test_good w) (test_within w)
    (stage_pred D L μ b hk h.range)) ω)

theorem stage_expected (w : H T) :
    Integrable (fun ω => ⟪w,X T uₖ ω⟫) P ∧
    (∫ ω, ⟪w,X T uₖ ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫ := by
  have hw := active_window L b h (test_good w) (test_within w) (stage_pred D L μ b hk h.range)
  obtain ⟨hi,he⟩ := simple_mean D hw (T+1:ℕ)
  have heq := stage_center D L μ b hk h w
  simp only [inner_sub_right] at heq
  have hint := hi.congr heq.symm
  have hi' := hint.add (integrable_const ⟪w,deterministic T μ hk⟫)
  simp only [Pi.add_def,sub_add_cancel] at hi'
  rw [← integral_congr_ae heq,integral_sub hi' (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_eq_zero] at he
  exact ⟨hi',he⟩

omit [F.IsComplete P] in
theorem expected_mean (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) (hexp : ∀ w : H T,
      Integrable (fun ω => ⟪w,X T v ω⟫) P ∧
      (∫ ω, ⟪w,X T v ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫) :
    ∀ᵐ z ∂Clock.spaceTime T, (∫⁻ ω, V v ω z ∂P) = Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2 := by
  have : SigmaFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hm := V_meas hv
  have h1 : Measurable (fun z => ∫⁻ ω, V v ω z ∂P) := hm.lintegral_prod_left'
  have h2 : Measurable (fun z : Plane => Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2) :=
    (measurable_heat μ).comp (f:=fun z : Plane => (z.1 + 1/(k:ℝ),z.2))
      ((measurable_fst.add measurable_const).prodMk measurable_snd)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h1 h2 ?_
  intro S hs hf
  let w : H T := indicatorConstLp 2 hs hf.ne (1:ℝ)
  have he : ∀ᵐ ω ∂P, 0 ≤ ⟪w,X T v ω⟫ ∧
      ENNReal.ofReal ⟪w,X T v ω⟫ = ∫⁻ z in S, V v ω z ∂Clock.spaceTime T := by
    filter_upwards [X_ae T hv hr] with ω hw
    exact indicator_lint hs hf.ne (X T v ω) (f:=PathSpace.value (slices v ω)) hw
      (fun z => NNReal.coe_nonneg (v z.1.toNNReal ω z.2))
  obtain ⟨hi,he'⟩ := hexp w
  have ht := (indicator_lint hs hf.ne (deterministic T μ hk) (deterministic_ae T μ hk)
    (fun z => HeatStart.nonneg μ (z.1 + 1/(k:ℝ)) z.2)).2
  have he1 : (∫⁻ ω, ∫⁻ z in S, V v ω z ∂Clock.spaceTime T ∂P) =
      ENNReal.ofReal ⟪w,deterministic T μ hk⟫ := by
    refine (lintegral_congr_ae (he.mono fun _ hw => hw.2.symm)).trans ?_
    exact (ofReal_integral_eq_lintegral_ofReal hi (he.mono fun _ hw => hw.1)).symm.trans
      (congrArg ENNReal.ofReal he')
  refine (lintegral_lintegral_swap (μ:=P) (ν:=(Clock.spaceTime T).restrict S) (f:=V v)
    hm.aemeasurable).symm.trans (he1.trans (ht.trans ?_))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (strip_ae T)] with z hz
  exact heat_eq μ (add_pos hz.1 (by positivity : 0 < 1/(k:ℝ))) z.2

theorem stage_mean (T : ℕ) :
    ∀ᵐ z ∂Clock.spaceTime T, (∫⁻ ω, V uₖ ω z ∂P) = Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2 :=
  expected_mean μ hk T (stage_pred D L μ b hk h.range) (stage_rep D L μ b hk h.range)
    (stage_expected D L μ b hk h)

end SHEClosed.Actual.Tight

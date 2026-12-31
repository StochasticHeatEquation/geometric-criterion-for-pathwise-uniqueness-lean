import Unified.Hit27.HitGaussian27
import Unified.Laplace30.Short
import Unified.HeatStart

/- Split the upper state X = Y + Z into Y outside the large ball
   and the increment Y inside plus all of Z. The nonzero base is
   permitted by the original relative short-Laplace estimate. -/
noncomputable section
open MeasureTheory Filter Set Real SheTheorem
open scoped Topology NNReal ENNReal
namespace Unified.Hit27
open Laplace30

variable {u v R x b M k a C C₁ ε : ℝ} {Q : Terminal}

theorem test_ok (hu : 0 < u) (x R b : ℝ) :
    Test (test x R u b) (((u^b)^2)⁻¹) := by
  unfold test
  refine ⟨measurable_const.indicator measurableSet_ball,?_,?_⟩
  · intro y
    exact indicator_nonneg (fun _ _ => by positivity) y
  intro y
  by_cases hy : y ∈ Metric.ball x (3/4*R*√u)
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy]
  positivity

theorem test_value (x R u b : ℝ) (μ : State) :
    obs (test x R u b) μ =
      μ.toMeasure.real (Metric.ball x (3/4*R*√u)) / (u^b)^2 := by
  rw [obs,test,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  simp only [div_eq_mul_inv]

def increment (x R u : ℝ) (Y Z : State) : State :=
  Y.restrict (Metric.ball x (R*√u)) + Z

theorem split_state (x R u : ℝ) (Y Z : State) :
    Y.restrict (Metric.ball x (R*√u))ᶜ + increment x R u Y Z = Y + Z := by
  unfold increment
  rw [← add_assoc,add_comm (Y.restrict (Metric.ball x (R*√u))ᶜ)]
  congr 1
  apply Subtype.ext
  exact Measure.restrict_add_restrict_compl measurableSet_ball

theorem increment_mass {Y Z : State}
    (hy : Y.toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b)
    (hz : mass Z ≤ u^b) :
    mass (increment x R u Y Z) ≤ (C₁+1)*u^b := by
  have h : mass (increment x R u Y Z) =
      Y.toMeasure.real (Metric.ball x (R*√u)) + mass Z := by
    rw [increment,mass,FiniteMeasure.toMeasure_add,Measure.real,Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      FiniteMeasure.restrict_measure_eq,Measure.restrict_apply MeasurableSet.univ,univ_inter] <;> rfl
  rw [h,add_mul,one_mul]
  exact add_le_add hy hz

def outsideRate (b M C₁ : ℝ) := 2 * √(4*π) * exp ((M+2*b)^2) * C₁

theorem exterior_loss (hp : ∀ μ, IsProbabilityMeasure (Q μ)) (hm : OrdinaryMean Q v)
    (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|) (hk : 0 ≤ k)
    (hv : 0 < v) (hv' : v ≤ 2*lag u) (hR : 8 ≤ R) (hc : 0 ≤ C₁)
    (Y : State) (hy : HeatStart.evolve Y (2*u) x ≤ C₁*u^k) (b M : ℝ) :
    1 - value Q (test x R u b) (Y.restrict (Metric.ball x (R*√u))ᶜ) ≤
      outsideRate b M C₁ * u^M := by
  let B := Metric.ball x (R*√u)
  let W := Y.restrict Bᶜ
  let f := test x R u b
  let A := 2 * √(4*π) * exp ((M+2*b)^2) * u^M
  have hA : 0 ≤ A := by unfold A; positivity
  have hf := test_ok hu x R b
  letI := hp W
  obtain ⟨hi,he⟩ := hm W f _ hf
  have hh := HeatStart.slice_integrable Y (by positivity : 0 < 2*u) x
  have bound : (∫ y in Bᶜ, heatKernel (2*u) (x-y) ∂Y.toMeasure) ≤ C₁ := by
    refine (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun y => heatKernel_nonneg _ _) hh).trans ?_
    exact hy.trans (mul_le_of_le_one_right hc (rpow_le_one hu.le hu1 hk))
  refine (hf.loss_le_mean Q W hi).trans (he.le.trans ?_)
  change (∫ y, smooth v f y ∂W.toMeasure) ≤ _
  rw [show W.toMeasure = Y.toMeasure.restrict Bᶜ from rfl]
  have lower : 0 ≤ᵐ[Y.toMeasure.restrict Bᶜ] smooth v f :=
    ae_of_all _ fun y => integral_nonneg fun z =>
      mul_nonneg (heatKernel_nonneg _ _) (hf.nonneg _)
  have upper : smooth v f ≤ᵐ[Y.toMeasure.restrict Bᶜ]
      fun y => A * heatKernel (2*u) (x-y) := by
    filter_upwards [ae_restrict_mem (μ:=Y.toMeasure) (show MeasurableSet Bᶜ from
      measurableSet_ball.compl)] with y hy
    exact outside hu hu1 hl hv hv' hR hy b M
  refine (integral_mono_of_nonneg lower (hh.integrableOn.const_mul A) upper).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left bound hA).trans_eq ?_
  unfold A outsideRate
  ring

def ShortError (Q : Terminal) (f : ℝ → ℝ) (v a C ε : ℝ) : Prop :=
  ∀ μ ν : State, delta Q f μ ν ≤ value Q f μ * (C * v^(-a) * mass ν + ε)

theorem deterministic_loss (hp : ∀ μ, IsProbabilityMeasure (Q μ)) (hm : OrdinaryMean Q v)
    (hu : 0 < u) (hu1 : u ≤ 1) (hl : 7 ≤ |log u|) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hv : lag u ≤ v) (hv' : v ≤ 2*lag u)
    (hR : 8 ≤ R) (hc : 0 ≤ C₁) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hshort : ShortError Q (test x R u b) v a C ε)
    (Y Z : State) (hy : HeatStart.evolve Y (2*u) x ≤ C₁*u^k)
    (hi : Y.toMeasure.real (Metric.ball x (R*√u)) ≤ C₁*u^b)
    (hz : mass Z ≤ u^b) (M : ℝ) :
    1 - value Q (test x R u b) (Y+Z) ≤
      (C*(C₁+1)) * u^b * (lag u)^(-a) + outsideRate b M C₁ * u^M + ε := by
  let W := Y.restrict (Metric.ball x (R*√u))ᶜ
  let N := increment x R u Y Z
  let f := test x R u b
  have ht := lag_pos hu
  have vpos := ht.trans_le hv
  have hw : 1 - value Q f W ≤ outsideRate b M C₁ * u^M :=
    exterior_loss hp hm hu hu1 hl hk vpos hv' hR hc Y hy b M
  letI := hp W
  have hd : value Q f W - value Q f (Y+Z) ≤ C*v^(-a)*mass N + ε := by
    rw [← split_state x R u Y Z]
    exact (hshort W N).trans (mul_le_of_le_one_left
      (add_nonneg (mul_nonneg (mul_nonneg hC (rpow_nonneg vpos.le _)) (mass_nonneg N)) he)
      ((test_ok hu x R b).value_le Q W))
  have hn : mass N ≤ (C₁+1)*u^b := increment_mass hi hz
  have h' : C*v^(-a)*mass N ≤ (C*(C₁+1))*u^b*(lag u)^(-a) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht hv (neg_nonpos.mpr ha)) hC) hn (mass_nonneg N)
      (mul_nonneg hC (rpow_nonneg ht.le _))).trans_eq ?_
    ring
  change 1 - value Q f (Y+Z) ≤ _
  linarith

end Unified.Hit27

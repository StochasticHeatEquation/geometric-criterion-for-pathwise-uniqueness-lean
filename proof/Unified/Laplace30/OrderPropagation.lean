import Unified.Laplace30.OrderCompare
import Unified.Local16.CoefficientFinite14

/-! The independent pair and the merged start. At the generator level we
use the original stable/Gaussian power. At transition level we compare
every future propagated Laplace test, at arbitrary elapsed times. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open SHEUnified.R3 (Start)
open Unified.Theory14.Dual (Model)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
set_option maxHeartbeats 280000
open Theory13 (action exponent laplace)
open Theory13.DC30 (laplace_le_one)
variable {D : Finset ℤ} {l α γ ξ : ℝ} {e x y w : Profile}

theorem sum_laplace (D : Finset ℤ) (l : ℝ) (x y w : Profile) :
    laplace D l (x+y) w = laplace D l x w * laplace D l y w := by
  simp only [laplace,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add,neg_add,exp_add]

theorem independent_generator (hl : 0 < l) (hξ : 0 < ξ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hx : x ∈ cone D) (hy : y ∈ cone D) (hw : w ∈ cone D) :
    let A := action D l α e (exponent ξ γ α)
    A x w * laplace D l y w + laplace D l x w * A y w ≤ A (x+y) w := by
  have hb : (∑ i ∈ D, e i * (w i)^α * exponent ξ γ α (x i)) +
      (∑ i ∈ D, e i * (w i)^α * exponent ξ γ α (y i)) ≤
      ∑ i ∈ D, e i * (w i)^α * exponent ξ γ α ((x+y) i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add]
    have ei : 0 ≤ e i := by rcases he i hi with h|h <;> simp [h]
    exact mul_le_mul_of_nonneg_left
      (Local16.DotCoefficient14.power_superadd_original hξ ha hg (hx i hi) (hy i hi))
      (mul_nonneg ei (rpow_nonneg (hw i hi) _))
  have hp : 0 ≤ l * (laplace D l x w * laplace D l y w) :=
    mul_nonneg hl.le (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have hm : (∑ i ∈ D, w i * Theory13.heat D l (x+y) i) =
      (∑ i ∈ D, w i * Theory13.heat D l x i) + ∑ i ∈ D, w i * Theory13.heat D l y i := by
    simp only [Theory13.heat_symmetric D l w,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  dsimp only [action]
  rw [sum_laplace,hm]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hp))
  exact le_of_eq (by ring)

variable {Ω Λ Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Θ]
    {P : Measure Ω} {R : Measure Λ} {M : Measure Θ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure M]
    {A : Ω → Profile} {B : Λ → Profile} {C : Θ → Profile}

structure Observation (D : Finset ℤ) (P : Measure Ω) (A : Ω → Profile) : Prop where
  meas : Measurable A
  pos : ∀ᵐ z ∂P, A z ∈ cone D

def Dominates (D : Finset ℤ) (l : ℝ) (P : Measure Ω) (R : Measure Λ)
    (A : Ω → Profile) (B : Λ → Profile) : Prop :=
  ∀ w ∈ cone D, (∫ z, laplace D l (A z) w ∂P) ≤ ∫ z, laplace D l (B z) w ∂R

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem Observation.add (a : Observation D P A) (b : Observation D R B) :
    Observation D (P.prod R) (fun z => A z.1 + B z.2) := by
  refine ⟨(a.meas.comp measurable_fst).add (b.meas.comp measurable_snd),?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=R)).ae a.pos,
    (Measure.quasiMeasurePreserving_snd (μ:=P)).ae b.pos] with z hx hy
  exact fun i hi => add_nonneg (hx i hi) (hy i hi)

theorem Observation.integrable (a : Observation D P A)
    (hl : 0 < l) (hw : w ∈ cone D) : Integrable (fun z => laplace D l (A z) w) P := by
  have hc : Continuous (fun u => laplace D l u w) := by unfold laplace; fun_prop
  refine Integrable.of_bound (hc.measurable.comp a.meas).aestronglyMeasurable 1 ?_
  filter_upwards [a.pos] with z hx
  rw [Real.norm_of_nonneg (show 0 ≤ laplace D l (A z) w from (exp_pos _).le)]
  exact laplace_le_one hl hx hw

theorem Observation.separate (a : Observation D P A) (b : Observation D R B)
    (hl : 0 < l) (hw : w ∈ cone D) :
    (∫ z, laplace D l (A z.1 + B z.2) w ∂P.prod R) =
      (∫ z, laplace D l (A z) w ∂P) * ∫ z, laplace D l (B z) w ∂R := by
  rw [integral_prod _ ((a.add b).integrable hl hw)]
  simp only [sum_laplace]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

def blend (D : Finset ℤ) (l : ℝ) (M : Measure Θ) (C : Θ → Profile) (x : Profile) :=
  ∫ z, laplace D l x (C z) ∂M

theorem Observation.blend_meas (c : Observation D M C) (l : ℝ) :
    Measurable (blend D l M C) := by
  have hc : Continuous (Function.uncurry (laplace D l)) := by
    unfold Function.uncurry laplace; fun_prop
  exact ((hc.measurable.comp (measurable_fst.prodMk
    (c.meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν:=M)).measurable

theorem Observation.blend_bound (c : Observation D M C) (hl : 0 < l)
    (hx : x ∈ cone D) : ‖blend D l M C x‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (by simp [Measure.real])
  filter_upwards [c.pos] with z hz
  rw [Real.norm_of_nonneg (show 0 ≤ laplace D l x (C z) from (exp_pos _).le)]
  exact laplace_le_one hl hx hz

theorem Observation.mixed (a : Observation D P A) (c : Observation D M C)
    (hl : 0 < l) :
    Integrable (fun z => laplace D l (A z.1) (C z.2)) (P.prod M) := by
  have hc : Continuous (Function.uncurry (laplace D l)) := by
    unfold Function.uncurry laplace; fun_prop
  refine Integrable.of_bound (hc.measurable.comp ((a.meas.comp measurable_fst).prodMk
    (c.meas.comp measurable_snd))).aestronglyMeasurable 1 ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=M)).ae a.pos,
    (Measure.quasiMeasurePreserving_snd (μ:=P)).ae c.pos] with z hx hw
  rw [Real.norm_of_nonneg (show 0 ≤ laplace D l (A z.1) (C z.2) from (exp_pos _).le)]
  exact laplace_le_one hl hx hw

theorem Dominates.blend_le (h : Dominates D l P R A B)
    (a : Observation D P A) (b : Observation D R B) (c : Observation D M C) (hl : 0 < l) :
    (∫ z, blend D l M C (A z) ∂P) ≤ ∫ z, blend D l M C (B z) ∂R := by
  unfold blend
  rw [← integral_prod _ (a.mixed c hl), ← integral_prod _ (b.mixed c hl),
    integral_prod_symm _ (a.mixed c hl), integral_prod_symm _ (b.mixed c hl)]
  refine integral_mono_ae (a.mixed c hl).integral_prod_right (b.mixed c hl).integral_prod_right ?_
  filter_upwards [c.pos] with z hz
  exact h (C z) hz

end Unified.Laplace30.DualOrder.Lattice

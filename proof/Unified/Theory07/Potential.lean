import Unified.Theory07.DensityTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07

variable {ℓ s m : ℝ} {h : ℝ → ℝ}

theorem kernel_integrable (hl : 0 < ℓ) (hh : Density h) (x : ℝ) :
    Integrable (fun y => kernel ℓ x y * h y) := by
  have hc : Continuous (kernel ℓ x) :=
    (continuous_const.mul (continuous_const.sub continuous_id).abs).rexp
  exact hh.integrable.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall (kernel_norm hl x))

theorem potential_continuous (hl : 0 < ℓ) (hh : Density h) :
    Continuous (potential ℓ h) := by
  refine continuous_of_dominated (F := fun x y => kernel ℓ x y * h y)
    (fun x => (kernel_integrable hl hh x).aestronglyMeasurable) ?_ hh.integrable.norm ?_
  · intro x
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (kernel_norm hl x y)
  · refine Eventually.of_forall fun y => ?_
    exact ((kernel_cont ℓ).comp (continuous_id.prodMk continuous_const)).mul continuous_const

def profile (ℓ s m : ℝ) (h : ℝ → ℝ) (x : ℝ) := max (potential ℓ h x - m) 0 / s

theorem profile_continuous (hl : 0 < ℓ) (hh : Density h) (s m : ℝ) :
    Continuous (profile ℓ s m h) :=
  (((potential_continuous hl hh).sub continuous_const).max continuous_const).div_const _

/-- Primitive on a half-line, differentiated through an a.e. continuous representative. -/
theorem left_FTC {f g : ℝ → ℝ} (hf : ∀ x, IntegrableOn f (Iic x))
    (hg : Continuous g) (he : f =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (fun u => ∫ y in Iic u, f y) (g x) x := by
  have eq : (fun u => ∫ y in Iic u, f y) =
      fun u => (∫ y in x..u, g y) + ∫ y in Iic x, f y := by
    funext u
    apply sub_eq_iff_eq_add.mp
    rw [intervalIntegral.integral_Iic_sub_Iic (hf x) (hf u)]
    exact intervalIntegral.integral_congr_ae (Eventually.mono he fun _ hxy _ => hxy)
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).add_const _

theorem right_FTC {f g : ℝ → ℝ} (hf : ∀ x, IntegrableOn f (Ioi x))
    (hg : Continuous g) (he : f =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (fun u => ∫ y in Ioi u, f y) (-g x) x := by
  have eq : (fun u => ∫ y in Ioi u, f y) =
      fun u => (∫ y in u..x, g y) + ∫ y in Ioi x, f y := by
    funext u
    apply sub_eq_iff_eq_add.mp
    rw [intervalIntegral.integral_Ioi_sub_Ioi' (hf u) (hf x)]
    exact intervalIntegral.integral_congr_ae (Eventually.mono he fun _ hxy _ => hxy)
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).add_const _

def weight (a : ℝ) (h : ℝ → ℝ) (y : ℝ) := exp (a*y) * h y

def leftMass (ℓ : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  exp (-ℓ*x) * ∫ y in Iic x, weight ℓ h y

def rightMass (ℓ : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  exp (ℓ*x) * ∫ y in Ioi x, weight (-ℓ) h y

def slope (ℓ : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  ℓ * (rightMass ℓ h x - leftMass ℓ h x)

theorem split_potential (hl : 0 < ℓ) (hh : Density h) :
    potential ℓ h = fun x => leftMass ℓ h x + rightMass ℓ h x := by
  funext x
  unfold potential leftMass rightMass
  rw [← integral_add_compl (measurableSet_Iic (a := x)) (kernel_integrable hl hh x),
      compl_Iic, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Iic
    intro y hy
    dsimp only [kernel, weight]
    rw [abs_of_nonneg (sub_nonneg.mpr (show y ≤ x from hy)), ← mul_assoc, ← exp_add]
    ring_nf
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [kernel, weight]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (show x < y from hy))), ← mul_assoc, ← exp_add]
    ring_nf

theorem weight_cont (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) : Continuous (weight a g) :=
  (continuous_const.mul continuous_id).rexp.mul hg

theorem weight_ae (a : ℝ) {g : ℝ → ℝ} (he : h =ᵐ[volume] g) :
    weight a h =ᵐ[volume] weight a g :=
  he.mono fun _ hxy => congrArg (_ * ·) hxy

theorem weight_integrable (hh : Density h) (a x : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hb : ∀ y ∈ E, a*y ≤ a*x) : IntegrableOn (weight a h) E := by
  have hc : Continuous (fun y : ℝ => exp (a*y)) := (continuous_const.mul continuous_id).rexp
  refine (hh.integrable.restrict (s := E)).bdd_mul hc.aestronglyMeasurable (c := exp (a*x)) ?_
  filter_upwards [ae_restrict_mem hE] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (hb y hy)

theorem left_deriv (hl : 0 < ℓ) (hh : Density h) {g : ℝ → ℝ}
    (hg : Continuous g) (he : h =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (leftMass ℓ h) (g x - ℓ * leftMass ℓ h x) x := by
  have ht := left_FTC (f := weight ℓ h)
    (fun u => weight_integrable hh ℓ u measurableSet_Iic
      (fun _ hy => mul_le_mul_of_nonneg_left hy hl.le)) (weight_cont ℓ hg) (weight_ae ℓ he) x
  have hd := (((hasDerivAt_id' x).const_mul (-ℓ)).exp).mul ht
  have hc : exp (-ℓ*x) * exp (ℓ*x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  convert hd using 1 <;> try rfl
  unfold leftMass weight
  linear_combination -g x * hc

theorem right_deriv (hl : 0 < ℓ) (hh : Density h) {g : ℝ → ℝ}
    (hg : Continuous g) (he : h =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (rightMass ℓ h) (ℓ * rightMass ℓ h x - g x) x := by
  have ht := right_FTC (f := weight (-ℓ) h)
    (fun u => weight_integrable hh (-ℓ) u measurableSet_Ioi
      (fun _ hy => mul_le_mul_of_nonpos_left (le_of_lt hy) (neg_nonpos.mpr hl.le)))
    (weight_cont (-ℓ) hg) (weight_ae (-ℓ) he) x
  have hd := (((hasDerivAt_id' x).const_mul ℓ).exp).mul ht
  have hc : exp (ℓ*x) * exp (-ℓ*x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  convert hd using 1 <;> try rfl
  unfold rightMass weight
  linear_combination g x * hc

theorem potential_system (hl : 0 < ℓ) (hh : Density h) {g : ℝ → ℝ}
    (hg : Continuous g) (he : h =ᵐ[volume] g) (x : ℝ) :
    HasDerivAt (potential ℓ h) (slope ℓ h x) x ∧
    HasDerivAt (slope ℓ h) (ℓ^2 * potential ℓ h x - 2*ℓ*g x) x := by
  have hL := left_deriv hl hh hg he x
  have hR := right_deriv hl hh hg he x
  rw [split_potential hl hh]
  constructor
  · convert hL.add hR using 1
    unfold slope
    ring
  · convert (hR.sub hL).const_mul ℓ using 1 <;> try rfl
    ring

theorem maximizer_ode (hl : 0 < ℓ) (hs : 0 < s) (hh : Density h)
    (hm : ∀ k, Density k → energy ℓ s k ≤ energy ℓ s h) (x : ℝ) :
    HasDerivAt (potential ℓ h) (slope ℓ h x) x ∧
    HasDerivAt (slope ℓ h) (ℓ^2 * potential ℓ h x -
      2*ℓ*(max (potential ℓ h x - energy ℓ s h) 0 / s)) x :=
  potential_system hl hh (profile_continuous hl hh s (energy ℓ s h))
    (energy_maximizer_equation hl hs hh hm) x

#print axioms kernel_integrable
#print axioms potential_continuous
#print axioms profile_continuous
#print axioms left_FTC
#print axioms right_FTC
#print axioms split_potential
#print axioms weight_cont
#print axioms weight_ae
#print axioms weight_integrable
#print axioms left_deriv
#print axioms right_deriv
#print axioms potential_system
#print axioms maximizer_ode
#check maximizer_ode
end Unified.Theory07

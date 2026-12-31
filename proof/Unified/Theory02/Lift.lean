import Unified.Theory02.Feature

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
namespace Unified.Theory02

structure SmoothPair where
  u : ℝ → ℝ
  v : ℝ → ℝ
  U : Lsq
  V : Lsq
  hu : ⇑U =ᵐ[volume] u
  hv : ⇑V =ᵐ[volume] v
  diff : ∀ x, HasDerivAt u (v x) x

theorem prod_int {a b : Lsq} {f g : ℝ → ℝ}
    (hf : ⇑a =ᵐ[volume] f) (hg : ⇑b =ᵐ[volume] g) :
    Integrable (f*g) (volume : Measure ℝ) :=
  ((Lp.memLp a).integrable_mul (Lp.memLp b)).congr (hf.mul hg)

theorem prod_inner {a b : Lsq} {f g : ℝ → ℝ}
    (hf : ⇑a =ᵐ[volume] f) (hg : ⇑b =ᵐ[volume] g) :
    ⟪a,b⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [Real.inner_apply, hx, hy, mul_comm]

theorem cancel (a b : SmoothPair) : ⟪a.U,b.V⟫_ℝ = -⟪a.V,b.U⟫_ℝ := by
  rw [prod_inner a.hu b.hv, prod_inner a.hv b.hu]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => a.diff x) (fun x _ => b.diff x) (prod_int a.hu b.hv)
    (prod_int a.hv b.hu) (prod_int a.hu b.hu)

def SmoothPair.vec (a : SmoothPair) (l : ℝ) : Lsq :=
  (√(2*l))⁻¹ • (l • a.U - a.V)

variable {l : ℝ}

theorem vec_inner (hl : 0 < l) (a b : SmoothPair) :
    ⟪a.vec l,b.vec l⟫_ℝ = (⟪a.V,b.V⟫_ℝ+l^2*⟪a.U,b.U⟫_ℝ)/(2*l) := by
  simp only [SmoothPair.vec, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, cancel a b]
  have hs := Real.sq_sqrt (show 0 ≤ 2*l by positivity)
  rw [show (⟪a.V,b.V⟫_ℝ+l^2*⟪a.U,b.U⟫_ℝ)/(2*l) =
    (⟪a.V,b.V⟫_ℝ+l^2*⟪a.U,b.U⟫_ℝ)/(√(2*l))^2 by rw [hs]]
  ring

theorem tail_int (hl : 0 < l) (x : ℝ) {a : Lsq} {f : ℝ → ℝ}
    (hf : ⇑a =ᵐ[volume] f) :
    IntegrableOn (fun u => f u * exp (-l*u)) (Ioi x) := by
  have h : ⇑(tailVec hl x) =ᵐ[volume] tailFn l x := (tail_mem hl x).coeFn_toLp
  refine (prod_int hf h).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro u hu
  simp [tailFn, hu]

theorem tail_eval (hl : 0 < l) (x : ℝ) {a : Lsq} {f : ℝ → ℝ}
    (hf : ⇑a =ᵐ[volume] f) :
    ⟪a,tailVec hl x⟫_ℝ = ∫ u in Ioi x, f u * exp (-l*u) := by
  have h : ⇑(tailVec hl x) =ᵐ[volume] tailFn l x := (tail_mem hl x).coeFn_toLp
  rw [prod_inner hf h, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Ioi x <;> simp [tailFn, hu]

theorem reproduce (hl : 0 < l) (x : ℝ) (a : SmoothPair) :
    ⟪a.vec l,feature hl x⟫_ℝ = a.u x := by
  let F := fun y => a.u y * exp (-l*y)
  let D := fun y => a.v y * exp (-l*y) - l*(a.u y * exp (-l*y))
  have hd (y : ℝ) : HasDerivAt F (D y) y := by
    unfold F D
    convert (a.diff y).mul (((hasDerivAt_id' y).const_mul (-l)).exp) using 1
    ring
  have hu := tail_int hl x a.hu
  have hv := tail_int hl x a.hv
  have hi : IntegrableOn D (Ioi x) := hv.sub (hu.const_mul l)
  have hz := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ => hd y) hi hu
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hd y) hi hz
  unfold D F at h
  rw [integral_sub hv (hu.const_mul l), integral_const_mul] at h
  simp only [SmoothPair.vec, feature, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, tail_eval hl x a.hu, tail_eval hl x a.hv]
  rw [show -l*x = -(l*x) by ring, exp_neg] at h
  rw [show (∫ y in Ioi x, a.v y * exp (-l*y)) =
    l * (∫ y in Ioi x, a.u y * exp (-l*y)) - a.u x * (exp (l*x))⁻¹ by linarith]
  have hs : 0 < √(2*l) := by positivity
  field_simp
  ring

#print axioms vec_inner
#print axioms reproduce
end Unified.Theory02

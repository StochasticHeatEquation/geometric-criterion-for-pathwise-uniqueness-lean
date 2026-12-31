import Unified.Theory07.Attainment
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace
namespace Unified.Theory07

/- Adapted from Theory02.Feature and Theory02.Kernel at d5c5d81e9.
The standalone worktrees do not share compiled group modules. -/
abbrev Lsq := Lp ℝ 2 (volume : Measure ℝ)

def tailFn (l x : ℝ) := (Ioi x).indicator (fun u : ℝ => exp (-l*u))

variable {l : ℝ}

theorem tail_prod (l x y : ℝ) :
    (fun u => tailFn l x u * tailFn l y u) =
      (Ioi (max x y)).indicator (fun u => exp (-(2*l)*u)) := by
  funext u
  simp only [tailFn, indicator, mem_Ioi, max_lt_iff]
  by_cases hx : x < u <;> by_cases hy : y < u <;> simp [hx, hy]
  rw [← exp_add]
  congr 1
  ring

theorem tail_mem (hl : 0 < l) (x : ℝ) : MemLp (tailFn l x) 2 (volume : Measure ℝ) := by
  have h : Continuous (fun u : ℝ => exp (-l*u)) := by fun_prop
  apply (memLp_two_iff_integrable_sq
    (h.measurable.indicator measurableSet_Ioi).aestronglyMeasurable).mpr
  change Integrable (fun u => tailFn l x u ^ 2)
  simp only [sq]
  rw [tail_prod, max_self]
  exact (integrableOn_exp_mul_Ioi (by linarith : -(2*l) < 0) x).integrable_indicator
    measurableSet_Ioi

def tailVec (hl : 0 < l) (x : ℝ) : Lsq := (tail_mem hl x).toLp (tailFn l x)
def feature (hl : 0 < l) (x : ℝ) : Lsq := (√(2*l)*exp (l*x)) • tailVec hl x

theorem tail_inner (hl : 0 < l) (x y : ℝ) :
    ⟪tailVec hl x,tailVec hl y⟫_ℝ = exp (-(2*l)*max x y)/(2*l) := by
  rw [L2.inner_def]
  calc
    _ = ∫ u, tailFn l x u * tailFn l y u := by
      apply integral_congr_ae
      filter_upwards [(tail_mem hl x).coeFn_toLp, (tail_mem hl y).coeFn_toLp] with u hx hy
      unfold tailVec
      rw [hx, hy, Real.inner_apply, mul_comm]
    _ = _ := by
      rw [tail_prod, integral_indicator measurableSet_Ioi,
        integral_exp_mul_Ioi (by linarith : -(2*l) < 0), neg_div_neg_eq]

theorem feature_inner (hl : 0 < l) (x y : ℝ) :
    ⟪feature hl x,feature hl y⟫_ℝ = exp (-l * |x-y|) := by
  rw [feature, feature, real_inner_smul_left, real_inner_smul_right, tail_inner]
  calc
    _ = (√(2*l))^2/(2*l) * (exp (l*x) * exp (l*y) * exp (-(2*l)*max x y)) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity), div_self (by positivity), one_mul, ← exp_add, ← exp_add]
      congr 1
      rcases le_total x y with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring


variable {u v : ℝ → ℝ}

theorem feature_norm (hl : 0 < l) (x : ℝ) : ‖feature hl x‖ = 1 := by
  have h : ‖feature hl x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, feature_inner]
    simp
  nlinarith [norm_nonneg (feature hl x)]

theorem continuous_feature (hl : 0 < l) : Continuous (feature hl) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have eq : (fun y => dist (feature hl y) (feature hl x)) =
      (fun y => √(1 - 2 * exp (-l * |y-x|) + 1)) := by
    funext y
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
      feature_norm, feature_norm, feature_inner, one_pow]
  have h : Continuous (fun y => dist (feature hl y) (feature hl x)) := by rw [eq]; fun_prop
  simpa only [dist_self] using h.tendsto x

def embed (hl : 0 < l) (u : ℝ → ℝ) := ∫ x, u x • feature hl x
def interaction (l : ℝ) (u v : ℝ → ℝ) := ∫ x, u x * potential l v x

theorem feature_L1 (hl : 0 < l) (hu : Integrable u) :
    Integrable (fun x => u x • feature hl x) := by
  refine hu.norm.mono' (hu.aestronglyMeasurable.smul
    (continuous_feature hl).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  simp [norm_smul,feature_norm]

theorem embed_inner (hl : 0 < l) (hu : Integrable u) (p : Lsq) :
    ⟪p,embed hl u⟫_ℝ = ∫ x, u x * ⟪p,feature hl x⟫_ℝ := by
  simp_rw [← real_inner_smul_right]
  exact ((innerSL ℝ p).integral_comp_comm (feature_L1 hl hu)).symm

theorem interaction_inner (hl : 0 < l) (hu : Integrable u) (hv : Integrable v) :
    interaction l u v = ⟪embed hl v,embed hl u⟫_ℝ := by
  rw [embed_inner hl hu]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm (feature hl x),embed_inner hl hv]
  simp only [potential,kernel,feature_inner,mul_comm (v _)]

theorem signed_nonnegative (hl : 0 < l) (hu : Integrable u) :
    0 ≤ interaction l u u := by
  rw [interaction_inner hl hu hu, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem signed_expansion (hl : 0 < l) (hu : Integrable u) (hv : Integrable v) (η : ℝ) :
    interaction l (fun x => u x - η*v x) (fun x => u x - η*v x) =
      interaction l u u - 2*η*interaction l u v + η^2*interaction l v v := by
  have hi : Integrable (fun x => u x - η*v x) := hu.sub (hv.const_mul _)
  have he : embed hl (fun x => u x - η*v x) = embed hl u - η • embed hl v := by
    unfold embed
    simp only [sub_smul, mul_smul]
    rw [integral_sub (g := fun x => η • v x • feature hl x) (feature_L1 hl hu) ((feature_L1 hl hv).smul η),integral_smul]
  rw [interaction_inner hl hi hi, he, interaction_inner hl hu hu,interaction_inner hl hu hv,
      interaction_inner hl hv hv, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (embed hl v)]
  ring

theorem interaction_lower (hl : 0 < l) (hu : Integrable u) (hv : Integrable v) (η : ℝ) :
    2*η*interaction l u v - η^2*interaction l v v ≤ interaction l u u := by
  have h := signed_nonnegative hl (show Integrable (fun x => u x - η*v x) from
    hu.sub (hv.const_mul η))
  rw [signed_expansion hl hu hv] at h
  linarith

#print axioms tail_prod
#print axioms tail_mem
#print axioms tail_inner
#print axioms feature_inner
#print axioms feature_norm
#print axioms continuous_feature
#print axioms feature_L1
#print axioms embed_inner
#print axioms interaction_inner
#print axioms signed_nonnegative
#print axioms signed_expansion
#print axioms interaction_lower
#check interaction_lower
end Unified.Theory07

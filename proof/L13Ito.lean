import L13Moments

/- The finite-dimensional Itô isometry on a single cell, with arbitrary
   adapted L² Hilbert coefficients. No fourth moment, independence from
   either solution, or common null set of times is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 750000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

theorem inc_cov (i j : Fin R.width) (hst : s ≤ t) :
    P[inc R W i s t * inc R W j s t | F s] =ᵐ[P]
      fun _ => if i = j then (t:ℝ)-s else 0 := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s)
    ((inc_mem R W i hst).integrable_mul (inc_mem R W j hst))
  · intro _ _ _
    exact (integrable_const _).integrableOn
  · intro A hA _
    simp only [Pi.mul_apply]
    rw [conditional_covariance R W i j hst hA,setIntegral_const,smul_eq_mul]
    split <;> ring
  exact aestronglyMeasurable_const

theorem weighted_prod (i j : Fin R.width) (hst : s ≤ t) {v : Ω → ℝ}
    (hv : Measurable[F s] v)
    (hi : Integrable (v * (inc R W i s t * inc R W j s t)) P) :
    (∫ ω, v ω * (inc R W i s t ω * inc R W j s t ω) ∂P) =
      (∫ ω, v ω ∂P) * (if i = j then (t:ℝ)-s else 0) := by
  have he := condExp_mul_of_stronglyMeasurable_left hv.stronglyMeasurable hi
    ((inc_mem R W i hst).integrable_mul (inc_mem R W j hst))
  change (∫ ω, (v * (inc R W i s t * inc R W j s t)) ω ∂P) = _
  rw [← integral_condExp (F.le s),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [he,inc_cov R W i j hst] with ω hw hz
  rw [hw,Pi.mul_apply,hz]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def term (i : Fin R.width) (hst : s ≤ t) (x : Ω → E)
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) : Lp E 2 P :=
  (adapted_mem R W i hst hx hm).toLp _

lemma term_ae (i : Fin R.width) (hst : s ≤ t) {x : Ω → E}
    (hx : Measurable[F s] x) (hm : MemLp x 2 P) :
    ⇑(term R W i hst x hx hm) =ᵐ[P] fun ω => inc R W i s t ω • x ω :=
  (adapted_mem R W i hst hx hm).coeFn_toLp

lemma terms_inner (i j : Fin R.width) (hst : s ≤ t) {x y : Ω → E}
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F s] y) (hn : MemLp y 2 P) :
    ⟪term R W i hst x hx hm,term R W j hst y hy hn⟫ =
      ⟪hm.toLp _,hn.toLp _⟫ * (if i = j then (t:ℝ)-s else 0) := by
  let u := term R W i hst x hx hm
  let v := term R W j hst y hy hn
  let w := fun ω => ⟪x ω,y ω⟫
  have hw : Measurable[F s] w := by
    let : MeasurableSpace Ω := F s
    exact (show Continuous (fun z : E × E => ⟪z.1,z.2⟫) by fun_prop).measurable.comp
      (hx.prodMk hy)
  have he : (fun ω => ⟪u ω,v ω⟫) =ᵐ[P] w * (inc R W i s t * inc R W j s t) := by
    filter_upwards [term_ae R W i hst hx hm,term_ae R W j hst hy hn] with ω h₁ h₂
    simp only [u,v,w,h₁,h₂,Pi.mul_apply,real_inner_smul_left,real_inner_smul_right]
    ring
  have hi := (L2.integrable_inner (𝕜:=ℝ) u v).congr he
  rw [L2.inner_def,L2.inner_def,integral_congr_ae he]
  refine (weighted_prod R W i j hst hw hi).trans ?_
  apply congrArg (· * _)
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp,hn.coeFn_toLp] with ω h₁ h₂
  rw [h₁,h₂]

lemma past_inner (i : Fin R.width) (hst : s ≤ t) {x y : Ω → E}
    (hx : Measurable[F s] x) (hm : MemLp x 2 P)
    (hy : Measurable[F s] y) (hn : MemLp y 2 P) :
    ⟪hm.toLp _,term R W i hst y hy hn⟫ = 0 := by
  let v := term R W i hst y hy hn
  let w := fun ω => ⟪x ω,y ω⟫
  have hw : Measurable[F s] w := by
    let : MeasurableSpace Ω := F s
    exact (show Continuous (fun z : E × E => ⟪z.1,z.2⟫) by fun_prop).measurable.comp
      (hx.prodMk hy)
  have he : (fun ω => ⟪hm.toLp _ ω,v ω⟫) =ᵐ[P] w * inc R W i s t := by
    filter_upwards [hm.coeFn_toLp,term_ae R W i hst hy hn] with ω h₁ h₂
    simp only [v,w,h₁,h₂,Pi.mul_apply,real_inner_smul_right,mul_comm]
  rw [L2.inner_def,integral_congr_ae he]
  exact weighted_zero R W i hst hw ((L2.integrable_inner (𝕜:=ℝ) (hm.toLp _) v).congr he)

theorem finite_isometry (hst : s ≤ t) {x : Fin R.width → Ω → E}
    (hx : ∀ i, Measurable[F s] (x i)) (hm : ∀ i, MemLp (x i) 2 P) :
    ‖∑ i, term R W i hst (x i) (hx i) (hm i)‖ ^ 2 =
      ((t:ℝ)-s) * ∑ i, ‖(hm i).toLp _‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [terms_inner,ite_eq_left rfl,real_inner_self_eq_norm_sq,mul_comm]
  · intro j _ hij
    rw [terms_inner,ite_eq_right (Ne.symm hij),mul_zero]
  · simp

end OrderChain.Coordinate
#check OrderChain.Coordinate.finite_isometry
#print axioms OrderChain.Coordinate.past_inner
#print axioms OrderChain.Coordinate.finite_isometry

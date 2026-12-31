import ExteriorMGF
import ExteriorGrid
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal
noncomputable section
namespace Exterior
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 900000

def event (B : ℝ≥0 → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (y L : ℝ) : Set Ω :=
  {z | |B t z - y| < r N ∧
    (N:ℝ)/8 < ((Icc 3 N).filter fun i => L * r i ≤ |B (t - (h i).toNNReal) z - y|).card}

theorem ancestor_exterior_cost (B : ℝ≥0 → Ω → ℝ)
    (hw : IsBrownianReal (fun u => B u - B 0) P)
    {N : ℕ} (hn : 3 ≤ N) {t : ℝ≥0} (ht : h 3 ≤ t) (y : ℝ) {L : ℝ} (hl : 1 < L) :
    P.real (event B N t y L) ≤ exp (N - (1/2048:ℝ)*(L-1)^2*N) := by
  let W := fun u => B u - B 0
  let u := grid N t
  let X := fun i => W (u (i+1)) - W (u i)
  let V := fun i z => |X i z| / r i
  let S := Icc 3 N
  let l := (L-1)/32
  have lp : 0 < l := by unfold l; linarith
  have law (i) : HasLaw (X i) (gaussianReal 0 (nnDist (u (i+1):ℝ) (u i:ℝ))) P :=
    hw.toIsPreBrownianReal.hasLaw_sub _ _
  have ind : iIndepFun V P :=
    (hw.toIsPreBrownianReal.hasIndepIncrements.nat (mono N t)).comp
      (fun i x => |x| / r i) (fun i => by fun_prop)
  have vm (i) : AEMeasurable (V i) P := (law i).aemeasurable.abs.div_const _
  have eq := ind.mgf_sum₀ (t:=l) vm S
  have b (i) (hi : i ∈ S) := abs_mgf (law i) (rp i) (gap hi ht) lp.le
  have pos : 0 < mgf (∑ i ∈ S, V i) P l := by
    rw [eq]
    exact prod_pos (fun i hi => (b i hi).1)
  have upper : mgf (∑ i ∈ S, V i) P l ≤ exp (N * (1 + l^2/2)) := by
    rw [eq]
    refine (prod_le_prod₀ (fun i hi => (b i hi).1.le) (fun i hi => (b i hi).2)).trans ?_
    rw [prod_const, ← exp_nat_mul]
    have hcard : S.card ≤ N := by unfold S; rw [Nat.card_Icc]; omega
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
  let G := fun z => exp (l * (∑ i ∈ S, V i) z)
  have hi : Integrable G P := by
    by_contra nh
    exact pos.ne' (integral_undef nh)
  let a := l * ((L-1) * N / 32)
  have sub : event B N t y L ⊆ {z | exp a ≤ G z} := by
    intro z hz
    let A := S.filter fun i => L * r i ≤ |B (t - (h i).toNNReal) z - y|
    have last : u (N+1) = t := by simp [u,grid]
    have hfar : ∀ i ∈ A, L * r i ≤ |B (u i) z - y| := by
      intro i hi'
      obtain ⟨h1,h2⟩ := mem_filter.mp hi'
      simpa only [u,grid,ite_eq_left (mem_Icc.mp h1).2] using h2
    have hdet := deterministic hn (fun i => B (u i) z) y L
      (by rw [last]; exact hz.1) A (filter_subset _ _) hfar hz.2 hl
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ lp.le
    rw [Finset.sum_apply z S V]
    refine hdet.trans_eq (sum_congr rfl ?_)
    intro i _
    simp only [V,X,W,Pi.sub_apply,sub_sub_sub_cancel_right]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun z => (exp_pos _).le) hi (exp a)
  have hv := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=P) sub) (exp_pos a).le).trans
    (hm.trans upper)
  rw [mul_comm] at hv
  have hv' := (le_div_iff₀ (exp_pos a)).mpr hv
  rw [← exp_sub] at hv'
  refine hv'.trans_eq (congrArg exp ?_)
  unfold a l
  ring

#check ancestor_exterior_cost
#print axioms ancestor_exterior_cost
end Exterior

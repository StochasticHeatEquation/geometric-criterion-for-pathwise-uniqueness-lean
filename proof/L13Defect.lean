import L13Stability

/- Deterministic identities for the actual, unclipped Euler multiplier.
   They allow the consistency defect to be formed at the exact solution. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.Stability
open OrderChain.Smooth (Frame)
open OrderChain.Rank (H act act_ae)
open OrderChain.Coordinate (inc term term_ae)
set_option maxHeartbeats 650000

variable {L : ℝ}

lemma act_norm {g : ℝ → ℝ} (hg : Measurable g) (hl : 0 ≤ L)
    (hb : ∀ y, |g y| ≤ L) (x : H) : ‖act g x‖ ≤ L * ‖x‖ := by
  have h : ‖act g x‖ ≤ ‖L • x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [act_ae hg hb x,Lp.coeFn_smul L x] with y h₁ h₂
    rw [h₁,h₂,Pi.smul_apply,norm_mul,norm_smul,Real.norm_of_nonneg hl,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  rwa [norm_smul,Real.norm_of_nonneg hl] at h

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : SheTheorem.WhiteNoise P F) {s t : ℝ≥0}

def multiplier (G : Ω → Fin R.width → ℝ → ℝ) (s t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  1 + ∑ i, G ω i y * inc R W i s t ω

lemma expand {G : Ω → Fin R.width → ℝ → ℝ} (s t : ℝ≥0) (ω : Ω)
    (hm : ∀ i, Measurable (G ω i)) (hb : ∀ i y, |G ω i y| ≤ L) (x z : H) :
    act (multiplier R W G s t ω) x - act (multiplier R W G s t ω) z =
      (x-z) + ∑ i, inc R W i s t ω • act (G ω i) (x-z) := by
  let a := fun i => inc R W i s t ω
  let k := multiplier R W G s t ω
  have hk : Measurable k := by
    unfold k multiplier
    refine measurable_const.add ?_
    exact Finset.measurable_fun_sum Finset.univ (f:=fun i y => G ω i y * a i)
      fun i _ => (hm i).mul measurable_const
  have hl (y : ℝ) : |k y| ≤ |1| + ∑ i, L * |a i| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i y) (abs_nonneg _)
  let u := fun i => act (G ω i) (x-z)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (act k x) (act k z),act_ae hk hl x,act_ae hk hl z,
    Lp.coeFn_add (x-z) (∑ i, a i • u i),Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • u i),
    ae_all_iff.mpr fun i => Lp.coeFn_smul (a i) (u i),
    ae_all_iff.mpr fun i => act_ae (hm i) (hb i) (x-z),Lp.coeFn_sub x z]
    with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change (act k x - act k z) y = ((x-z) + ∑ i, a i • u i) y
  rw [h₁,h₄,Pi.sub_apply,Pi.add_apply,h₂,h₃,h₅,← mul_sub,← Pi.sub_apply,← h₈]
  change (1 + ∑ i, G ω i y * a i) * (x-z) y = _
  rw [add_mul,one_mul,Finset.sum_mul]
  apply congrArg ((x-z) y + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [h₆,Pi.smul_apply,smul_eq_mul]
  unfold u
  rw [h₇]
  ring

def defect (S : H →L[ℝ] H) (G : Ω → Fin R.width → ℝ → ℝ)
    (s t : ℝ≥0) (a v v' : Ω → H) (ω : Ω) :=
  S (act (multiplier R W G s t ω) (v ω)) + a ω - v' ω

def coef (S : H →L[ℝ] H) (G : Ω → Fin R.width → ℝ → ℝ)
    (x v : Ω → H) (i : Fin R.width) (ω : Ω) :=
  S (act (G ω i) (x ω - v ω))

lemma decompose (S : H →L[ℝ] H) {G : Ω → Fin R.width → ℝ → ℝ}
    {x x' a v v' : Ω → H} (ω : Ω)
    (hm : ∀ i, Measurable (G ω i)) (hb : ∀ i y, |G ω i y| ≤ L)
    (he : x' ω = S (act (multiplier R W G s t ω) (x ω)) + a ω) :
    x' ω - v' ω = S (x ω - v ω) +
      (∑ i, inc R W i s t ω • coef R S G x v i ω) + defect R W S G s t a v v' ω := by
  have h := congrArg S (expand R W s t ω hm hb (x ω) (v ω))
  rw [map_sub,map_add,map_sum] at h
  simp only [map_smul] at h
  unfold coef
  rw [he,defect,← h]
  abel

end OrderChain.Stability
#check OrderChain.Stability.decompose
#print axioms OrderChain.Stability.act_norm
#print axioms OrderChain.Stability.decompose

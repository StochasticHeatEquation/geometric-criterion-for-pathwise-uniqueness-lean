import L13Ito
import L13Grid

/- One-step L² stability and a discrete Gronwall bound. Orthogonality
   of the common past and the Itô sum is proved here on the given W.
   The separate remainder is the consistency error at the exact field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.Stability
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (term finite_isometry past_inner)
set_option maxHeartbeats 700000

lemma iterate {u r t : ℕ → ℝ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hu : ∀ j, 0 ≤ u j) (ht : ∀ j, 0 ≤ t j)
    (hm : ∀ j < N, t j ≤ t (j+1))
    (he : ∀ j < N, u (j+1) ≤ (1 + C * (t (j+1) - t j)) * u j + r j)
    (hr : ∀ j, 0 ≤ r j) :
    u N ≤ Real.exp (C * t N) * (u 0 + ∑ j ∈ Finset.range N, r j) := by
  suffices h : ∀ k ≤ N, u k ≤ Real.exp (C*t k) *
      (u 0 + ∑ j ∈ Finset.range k, r j) from h N le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    exact le_mul_of_one_le_left (hu 0) (Real.one_le_exp_iff.mpr (mul_nonneg hC (ht 0)))
  | succ k ih =>
    intro hk
    have hk' : k < N := hk
    have hm' : 0 ≤ t (k+1) - t k := sub_nonneg.mpr (hm k hk')
    have he' : 1 + C * (t (k+1)-t k) ≤ Real.exp (C * (t (k+1)-t k)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    rw [Finset.sum_range_succ,← add_assoc,mul_add]
    refine (he k hk').trans (add_le_add ?_
      (le_mul_of_one_le_left (hr k) (Real.one_le_exp_iff.mpr (mul_nonneg hC (ht _)))))
    refine (mul_le_mul_of_nonneg_right he' (hu k)).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih hk'.le) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc,← Real.exp_add,← mul_add,sub_add_cancel]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma quadratic {x y z : Lp E 2 P} (h : ⟪x,y⟫ = 0) (k : ⟪x,z⟫ = 0) :
    ‖x+y+z‖ ^ 2 ≤ ‖x‖^2 + 2 * ‖y‖^2 + 2 * ‖z‖^2 := by
  rw [add_assoc,norm_add_sq_real,inner_add_right,h,k]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y z) 2
  nlinarith [sq_nonneg (‖y‖-‖z‖)]

variable (R : Frame) {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : SheTheorem.WhiteNoise P F) {s t : ℝ≥0} {L : ℝ}

structure Cell (R : Frame) (W : SheTheorem.WhiteNoise P F) (s t : ℝ≥0) (L : ℝ)
    (d d' r : Lp E 2 P) where
  time : s ≤ t
  past : Ω → E
  adapted : Measurable[F s] past
  mem : MemLp past 2 P
  drift : ‖mem.toLp _‖ ≤ ‖d‖
  coefficient : Fin R.width → Ω → E
  pred : ∀ i, Measurable[F s] (coefficient i)
  sq : ∀ i, MemLp (coefficient i) 2 P
  bounded : ∀ i, ‖(sq i).toLp _‖ ≤ L * ‖d‖
  update : d' = mem.toLp _ + (∑ i, term R W i time (coefficient i) (pred i) (sq i)) + r
  centered : ⟪mem.toLp _,r⟫ = 0

def rate (R : Frame) (L : ℝ) := 2 * (R.width : ℝ) * L ^ 2

lemma rate_nonneg : 0 ≤ rate R L := by unfold rate; positivity

theorem cell_bound {d d' r : Lp E 2 P} (c : Cell R W s t L d d' r) :
    ‖d'‖ ^ 2 ≤ (1 + rate R L * ((t:ℝ)-s)) * ‖d‖ ^ 2 + 2 * ‖r‖ ^ 2 := by
  have hz : ⟪c.mem.toLp _,∑ i, term R W i c.time (c.coefficient i) (c.pred i) (c.sq i)⟫ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ =>
      past_inner R W i c.time c.adapted c.mem (c.pred i) (c.sq i)
  have hsum : ∑ i, ‖(c.sq i).toLp _‖ ^ 2 ≤ (R.width:ℝ) * (L * ‖d‖)^2 := by
    have h := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (c.bounded i) 2)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  rw [c.update]
  refine (quadratic hz c.centered).trans ?_
  rw [finite_isometry]
  have hm := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (NNReal.coe_le_coe.mpr c.time))
  have hd := pow_le_pow_left₀ (norm_nonneg _) c.drift 2
  refine (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)))
    (le_refl (2 * ‖r‖^2))).trans ?_
  unfold rate
  exact le_of_eq (by ring)

theorem multi_step {D Z : ℕ → Lp E 2 P} {q : ℕ → ℝ≥0} {N : ℕ}
    (c : ∀ j, j < N → Cell R W (q j) (q (j+1)) L (D j) (D (j+1)) (Z j)) :
    ‖D N‖ ^ 2 ≤ Real.exp (rate R L * q N) *
      (‖D 0‖ ^ 2 + ∑ j ∈ Finset.range N, 2 * ‖Z j‖ ^ 2) :=
  iterate (t:=fun j => (q j:ℝ)) (u:=fun j => ‖D j‖^2) (r:=fun j => 2*‖Z j‖^2)
    (rate_nonneg R) (fun _ => sq_nonneg _) (fun j => (q j).val_nonneg)
    (fun j hj => NNReal.coe_le_coe.mpr (c j hj).time) (fun j hj => cell_bound R W (c j hj))
    (fun _ => by positivity)

end OrderChain.Stability
#check OrderChain.Stability.multi_step
#print axioms OrderChain.Stability.cell_bound
#print axioms OrderChain.Stability.multi_step

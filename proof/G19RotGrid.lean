import G19RotConditional
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}

set_option maxHeartbeats 500000
variable (G : ElementaryGrid n) (a b : G.Data P F) (L : ℝ)
def rotOpen (i : Fin n) := {w | spent G a i w ≤ L}

theorem rotOpen_meas (i : Fin n) : MeasurableSet[F (G.left i)] (rotOpen G a L i) := by
  have hm : Measurable[F (G.left i)] (spent G a i) := by
    let : MeasurableSpace Ω := F (G.left i)
    refine Finset.measurable_fun_sum _ fun j hj => ?_
    rcases (Finset.mem_Iic.mp hj).eq_or_lt with rfl|h
    · exact cost_meas (m:=m) _ _
    exact (cost_meas (m:=m) (a j) _).mono (F.mono ((G.ordered j).trans (G.separated j i h))) le_rfl
  exact measurableSet_le hm measurable_const

def rotRoll (W : WhiteNoise P F) (G : ElementaryGrid n) (a : G.Data P F)
    (L : ℝ) (I : Finset (Fin n)) (w : Ω) : ℂ :=
  ∏ i ∈ I, rotCut W (a i) (G.right i) (rotOpen G a L i) w

theorem rotRoll_meas (W : WhiteNoise P F) (I : Finset (Fin n))
    (h : ∀ i ∈ I, G.right i ≤ t) : Measurable[F t] (rotRoll W G a L I) := by
  let : MeasurableSpace Ω := F t
  exact Finset.measurable_fun_prod _ fun i hi =>
    (rotCut_meas (m:=m) W (a i) (G.ordered i) (rotOpen_meas (m:=m) G a L i)).mono (F.mono (h i hi)) le_rfl

theorem rotRoll_global (W : WhiteNoise P F) (I : Finset (Fin n)) :
    Measurable (rotRoll W G a L I) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (rotCut_meas W (a i) (G.ordered i) (rotOpen_meas G a L i)).mono (F.le _) le_rfl

theorem rotRoll_eq (W : WhiteNoise P F) (I : Finset (Fin n)) (w : Ω) :
    rotRoll W G a L I w =
      rotPhi (∑ i ∈ I.filter (fun i => spent G a i w ≤ L), (a i).integral W (G.right i) w)
        (∑ i ∈ I.filter (fun i => spent G a i w ≤ L), cost (a i) (G.right i) w) := by
  unfold rotRoll
  rw [Finset.sum_filter,Finset.sum_filter]
  induction I using Finset.induction_on with
  | empty => simp [rotPhi,phase,normal]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,rotPhi_mul,ih]
    by_cases h : spent G a i w ≤ L <;>
      simp [rotCut,rotOpen,h,rotPhi,phase,normal]

theorem rotRoll_bound (W : WhiteNoise P F) (hL : 0 ≤ L)
    (I : Finset (Fin n)) (w : Ω) : ‖rotRoll W G a L I w‖ ≤ Real.exp (L/2) := by
  let S := I.filter (fun i => spent G a i w ≤ L)
  have hs : (∑ i ∈ S, cost (a i) (G.right i) w) ≤ L := by
    rcases S.eq_empty_or_nonempty with h|h
    · rwa [h,Finset.sum_empty]
    have hmax := (Finset.mem_filter.mp (S.max'_mem h)).2
    refine le_trans ?_ hmax
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_Iic.mpr (S.le_max' i hi)) (fun j _ _ => cost_nonneg W (a j) _ _)
  rw [rotRoll_eq,rotPhi_norm]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by norm_num))

theorem rotRoll_full (W : WhiteNoise P F) (w : Ω) (h : budget G a w ≤ L) :
    rotRoll W G a L Finset.univ w = rotPhi (G.integral a W w) (budget G a w) := by
  have he (i : Fin n) : spent G a i w ≤ L :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => cost_nonneg W (a j) _ _)) h
  rw [rotRoll_eq,Finset.filter_true_of_mem (fun i _ => he i)]
  rfl

theorem rot_grid (pair : whitePair W B) (hL : 0 ≤ L) (I : Finset (Fin n)) :
    (∫ w, rotRoll W G a L I w * rotRoll B G b L I w ∂P) = 1 := by
  have ht (S : Finset (Fin n)) :
      Integrable (fun w => rotRoll W G a L S w * rotRoll B G b L S w) P := by
    refine Integrable.of_bound
      ((rotRoll_global G a L W S).mul (rotRoll_global G b L B S)).aestronglyMeasurable
      (Real.exp (L/2) * Real.exp (L/2)) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (rotRoll_bound G a L W hL S w) (rotRoll_bound G b L B hL S w)
      (norm_nonneg _) (Real.exp_pos _).le
  induction I using Finset.induction_on_max with
  | empty => simp [rotRoll]
  | insert i S hS ih =>
    have hn : i ∉ S := fun hi => lt_irrefl i (hS i hi)
    have h (j) (hj : j ∈ S) := G.separated j i (hS j hj)
    have hy := (rotRoll_meas G a L W S h).mul (rotRoll_meas G b L B S h)
    have he : (fun w => rotRoll W G a L (insert i S) w * rotRoll B G b L (insert i S) w) =
        fun w => rotRoll W G a L S w * rotRoll B G b L S w *
          (rotCut W (a i) (G.right i) (rotOpen G a L i) w *
          rotCut B (b i) (G.right i) (rotOpen G b L i) w) := by
      funext w
      simp only [rotRoll,Finset.prod_insert hn]
      ring
    rw [he]
    have hti := ht (insert i S)
    rw [he] at hti
    exact (rot_slab pair (a i) (b i) _ (rotOpen_meas G a L i) (rotOpen_meas G b L i) hy hti).trans ih

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rotOpen
#print axioms SHEUnified.Group19.Triangle.rotOpen
#check @SHEUnified.Group19.Triangle.rotOpen_meas
#print axioms SHEUnified.Group19.Triangle.rotOpen_meas
#check @SHEUnified.Group19.Triangle.rotRoll
#print axioms SHEUnified.Group19.Triangle.rotRoll
#check @SHEUnified.Group19.Triangle.rotRoll_meas
#print axioms SHEUnified.Group19.Triangle.rotRoll_meas
#check @SHEUnified.Group19.Triangle.rotRoll_global
#print axioms SHEUnified.Group19.Triangle.rotRoll_global
#check @SHEUnified.Group19.Triangle.rotRoll_eq
#print axioms SHEUnified.Group19.Triangle.rotRoll_eq
#check @SHEUnified.Group19.Triangle.rotRoll_bound
#print axioms SHEUnified.Group19.Triangle.rotRoll_bound
#check @SHEUnified.Group19.Triangle.rotRoll_full
#print axioms SHEUnified.Group19.Triangle.rotRoll_full
#check @SHEUnified.Group19.Triangle.rot_grid
#print axioms SHEUnified.Group19.Triangle.rot_grid


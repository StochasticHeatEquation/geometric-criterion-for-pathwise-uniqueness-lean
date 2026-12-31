import G19Extra
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

abbrev Counts (ι : Type*) := ι → ℝ

def oneHit (i : ι) : Counts ι := fun j => if j = i then 1 else 0

def flag (S : Set (Counts ι)) (x : Counts ι) : ℝ := S.indicator (fun _ => 1) x

def stepTest (S : Set (Counts ι)) (x h : Counts ι) : ℝ :=
  flag S x + ∑ i, h i * (flag S (x + oneHit i) - flag S x)

theorem flag_diff (S : Set (Counts ι)) (x y : Counts ι) :
    |flag S x - flag S y| ≤ 1 := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [flag,hx,hy]

theorem one_arrival (S : Set (Counts ι)) (x h : Counts ι)
    (hn : ∀ i, h i = 0 ∨ 1 ≤ h i) (ht : ∑ i, h i ≤ 1) :
    flag S (x+h) = stepTest S x h := by
  by_cases z : h = 0
  · simp [z,stepTest]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp z
  have p (j) : 0 ≤ h j := (hn j).elim (fun e => e.ge) (fun e => zero_le_one.trans e)
  have l := (hn i).resolve_left hi
  have eq := le_antisymm (le_trans (Finset.single_le_sum
    (f:=h) (fun j _ => p j) (Finset.mem_univ i)) ht) l
  have he : h = oneHit i := by
    funext j
    by_cases e : j = i
    · simp [oneHit,e,eq]
    have h' := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=h) (show ({i,j} : Finset ι) ⊆ Finset.univ from Finset.subset_univ _)
      (fun k _ _ => p k)
    rw [Finset.sum_pair (Ne.symm e),eq] at h'
    simp only [oneHit,if_neg e]
    linarith [p j]
  rw [he,stepTest]
  simp only [oneHit,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem test_error (D B : MarkedPRM a P F) (C : Window a) (w : Ω)
    (S : Set (Counts ι)) (x h : Counts ι) (hn : ∀ i, h i = 0 ∨ 1 ≤ h i)
    (ht : ∑ i, h i ≤ (arrivals D B C w : ℝ)) :
    |flag S (x+h) - stepTest S x h| ≤ 4 * overrun D B C w := by
  by_cases l : arrivals D B C w ≤ 1
  · rw [one_arrival S x h hn (ht.trans (by exact_mod_cast l)),sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (overrun_pos ..)
  have g : 2 ≤ (arrivals D B C w : ℝ) := by exact_mod_cast (show 2 ≤ arrivals D B C w by omega)
  have h' : |∑ i, h i * (flag S (x + oneHit i) - flag S x)| ≤ (arrivals D B C w : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
    intro j _
    have p : 0 ≤ h j := (hn j).elim (fun e => e.ge) (fun e => zero_le_one.trans e)
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (flag_diff ..)
  have z : w ∈ {w | arrivals D B C w ≠ 0} := by
    change arrivals D B C w ≠ 0
    omega
  rw [stepTest,← sub_sub,overrun,indicator_of_mem z]
  exact (abs_sub _ _).trans ((add_le_add (flag_diff ..) h').trans (by linarith))

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.Counts
#print axioms SHEUnified.Group19.Triangle.Counts
#check @SHEUnified.Group19.Triangle.oneHit
#print axioms SHEUnified.Group19.Triangle.oneHit
#check @SHEUnified.Group19.Triangle.flag
#print axioms SHEUnified.Group19.Triangle.flag
#check @SHEUnified.Group19.Triangle.stepTest
#print axioms SHEUnified.Group19.Triangle.stepTest
#check @SHEUnified.Group19.Triangle.flag_diff
#print axioms SHEUnified.Group19.Triangle.flag_diff
#check @SHEUnified.Group19.Triangle.one_arrival
#print axioms SHEUnified.Group19.Triangle.one_arrival
#check @SHEUnified.Group19.Triangle.test_error
#print axioms SHEUnified.Group19.Triangle.test_error


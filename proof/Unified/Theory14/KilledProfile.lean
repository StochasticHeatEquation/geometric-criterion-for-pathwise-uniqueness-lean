import Unified.Theory14.KilledFlow
import Unified.Theory14.CandidateTaken
import Unified.Theory14.CoordinateGap

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

def inside (x : Profile) : Grid D := fun i => x i.val

theorem inside_pos {x : Profile} (hx : Nonneg D x) : 0 ≤ inside (D := D) x :=
  fun i => hx _ i.property

theorem inside_sum (D : Finset ℤ) (x : Profile) :
    ∑ i : ↥D, inside x i = ∑ i ∈ D, x i := Finset.sum_attach D x

/-- Auxiliary coordinates outside D stay unchanged. The heat equation
only reads the zero extension of the restriction to D. -/
def move (t : ℝ≥0) (x : Profile) (i : ℤ) : ℝ :=
  if h : i ∈ D then evolve L t (inside x) ⟨i,h⟩ else x i

theorem inside_move (t : ℝ≥0) (x : Profile) :
    inside (D := D) (move L t x) = evolve L t (inside x) := by
  funext i
  simp [inside,move,i.property]

theorem move_zero (x : Profile) (hx : Nonneg D x) : move L 0 x = x := by
  funext i
  rw [move,evolve_zero L (inside_pos hx)]
  split <;> rfl

theorem move_pos (t : ℝ≥0) (x : Profile) : Nonneg D (move L t x) := by
  intro i hi
  rw [move,dite_eq_left hi]
  exact evolve_pos L t _ _

theorem move_order (t : ℝ≥0) : Monotone (move L t) := by
  intro x y h i
  unfold move
  split
  · exact evolve_order L t (show inside (D := D) x ≤ inside y from fun j => h j.val) _
  · exact h i

theorem move_add (s t : ℝ≥0) (x : Profile) :
    move L (s+t) x = move L t (move L s x) := by
  funext i
  rw [move,move,inside_move,evolve_add]
  split
  · rfl
  · rename_i h
    rw [move,dite_eq_right h]

theorem move_mass (t : ℝ≥0) (x : Profile) (hx : Nonneg D x) :
    mass L (move L t x) ≤ mass L x := by
  rw [mass,mass,← inside_sum,← inside_sum,inside_move]
  exact mul_le_mul_of_nonneg_left (evolve_mass L t (inside_pos hx)) L.hl.le

theorem move_joint : Continuous (Function.uncurry (move L)) := by
  have h : Continuous (fun z : ℝ≥0 × Profile => evolve L z.1 (inside z.2)) :=
    (evolve_joint L).comp (continuous_fst.prodMk
      (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd))
  apply continuous_pi
  intro i
  by_cases hi : i ∈ D
  · simp only [Function.uncurry,move,dite_eq_left hi]
    exact (continuous_apply (⟨i,hi⟩ : ↥D)).comp h
  · simp only [Function.uncurry,move,dite_eq_right hi]
    exact (continuous_apply i).comp continuous_snd

theorem move_cont (x : Profile) : Continuous (fun t => move L t x) :=
  (move_joint L).comp (continuous_id.prodMk continuous_const)

theorem move_origin (t : ℝ≥0) : move L t 0 = 0 := by
  have he := (solves L 0 t).unique (zero_segment L (power_zero L) _ _) (power_mono L)
    ((orbit_zero L 0).trans (start_eq le_rfl)) (right_mem_Icc.mpr t.coe_nonneg)
  have hz : evolve L t 0 = 0 := he
  funext i
  rw [move,show inside (D := D) 0 = 0 from rfl,hz]
  split <;> rfl

theorem empty (L : Model ∅) (t : ℝ≥0) (x : Profile) : move L t x = x := by
  funext i
  simp [move]

def drift : Drift L where
  move := move L
  meas := (move_joint L).measurable
  zero := move_zero L
  pos := fun t x _ => move_pos L t x
  contract := move_mass L
end Unified.Theory14.Killed

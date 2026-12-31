import MPAtom
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable (W : Driver P F R)

lemma shorter (x y : Coef P F s) (h : s ≤ t) (k : s ≤ b) (ht : t ≤ b) :
    ⟪out W i x h,out W j y k⟫ = if i = j then ⟪x.box t,y.box b⟫ else 0 := by
  rw [split_out W y k h ht,inner_add_right,early W x _ h ht le_rfl,add_zero,
    split_box y h ht,inner_add_right]
  have he : ⟪x.box t,(y.later h).box b⟫ = 0 := disjoint le_rfl _ _
  rw [he,add_zero,boxes x y h]
  unfold out
  rw [terms_inner]
  split <;> simp

lemma simultaneous (x y : Coef P F s) (h : s ≤ t) (k : s ≤ b) :
    ⟪out W i x h,out W j y k⟫ = if i = j then ⟪x.box t,y.box b⟫ else 0 := by
  rcases le_total t b with l|l
  · exact shorter W x y h k l
  rw [real_inner_comm, shorter W y x k h l, real_inner_comm (y.box b)]
  simp only [eq_comm (a:=j) (b:=i)]

lemma ordered (x : Coef P F s) (y : Coef P F a) (h : s ≤ t) (k : a ≤ b) (ha : s ≤ a) :
    ⟪out W i x h,out W j y k⟫ = if i = j then ⟪x.box t,y.box b⟫ else 0 := by
  rcases le_total t a with l|l
  · have he : ⟪x.box t,y.box b⟫ = 0 := disjoint l _ _
    rw [early W x y h k l,he,ite_self]
  have he : ⟪x.box a,y.box b⟫ = 0 := disjoint le_rfl _ _
  rw [split_out W x h ha l,inner_add_left,early W x y ha k le_rfl,zero_add,
      split_box x ha l,inner_add_left,he,zero_add,simultaneous W _ y l k]

theorem cross (x : Coef P F s) (y : Coef P F a) (h : s ≤ t) (k : a ≤ b) :
    ⟪out W i x h,out W j y k⟫ = if i = j then ⟪x.box t,y.box b⟫ else 0 := by
  rcases le_total s a with l|l
  · exact ordered W x y h k l
  rw [real_inner_comm, ordered W y x k h l, real_inner_comm (y.box b)]
  simp only [eq_comm (a:=j) (b:=i)]
#print axioms cross

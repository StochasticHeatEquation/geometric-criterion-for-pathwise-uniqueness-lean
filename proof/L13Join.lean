import L13CompleteGraph

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Caps
open AnyRank.Refinement
open Unified.Group16Stop
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} {W : Driver P F R}
   {x y : Ω → H}

variable {c d : Fin R.width → Time P}


def join (d : Sample R P F 0 s) (e : Sample R P F s t) : Sample R P F 0 t where
  N := d.N + e.N
  time j := if j < d.N then d.time j else e.time (j - d.N)
  mono := by
    intro i j h
    dsimp only
    split_ifs with hi hj
    · exact d.mono h
    · exact (d.mono hi.le).trans (d.last.trans_le (e.first.symm.trans_le (e.mono (Nat.zero_le _))))
    · omega
    exact e.mono (by omega)
  first := by
    split
    · exact d.first
    next h =>
      have hd := d.last
      rw [show d.N = 0 by omega,d.first] at hd
      rw [Nat.zero_sub,e.first,hd]
  last := by
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,e.last]
  b j i := if j < d.N then d.b j i else e.b (j - d.N) i
  adapted j i := by
    by_cases h : j < d.N
    · rw [ite_eq_left h,ite_eq_left h]
      exact d.adapted _ _
    rw [ite_eq_right h,ite_eq_right h]
    exact e.adapted _ _
  mem j i := by
    split
    · exact d.mem _ _
    exact e.mem _ _

lemma join_input (d : Sample R P F 0 s) (e : Sample R P F s t) (i : Fin R.width) :
    input (join d e) i = input d i + input e i := by
  have h₁ (j) (hj : j ≤ d.N) : (join d e).time j = d.time j := by
    rcases eq_or_lt_of_le hj with h|h
    · subst j
      simp only [join,lt_self_iff_false,ite_false,Nat.sub_self,d.last,e.first]
    simp only [join,ite_eq_left h]
  have h₂ (j) : (join d e).time (d.N+j) = e.time j := by
    simp only [join,ite_eq_right (show ¬d.N+j<d.N by omega),Nat.add_sub_cancel_left]
  unfold input
  rw [show (join d e).N = d.N + e.N from rfl,Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [h₁ j h.le,h₁ (j+1) h]
    congr 1
    apply Lp.ext
    filter_upwards [((join d e).mem j i).coeFn_toLp,(d.mem j i).coeFn_toLp] with ω h₃ h₄
    rw [h₃,h₄]
    simp only [join,ite_eq_left h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h₂ j,Nat.add_assoc,h₂ (j+1)]
  congr 1
  apply Lp.ext
  filter_upwards [((join d e).mem (d.N+j) i).coeFn_toLp,(e.mem j i).coeFn_toLp] with ω h₃ h₄
  rw [h₃,h₄]
  simp only [join,ite_eq_right (show ¬d.N+j<d.N by omega),Nat.add_sub_cancel_left]

def gated (d : Sample R P F s t) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    Sample R P F s t where
  N := d.N
  time := d.time
  mono := d.mono
  first := d.first
  last := d.last
  b j i := A.indicator (d.b j i)
  adapted j i := by
    have h := d.first.symm.trans_le (d.mono (Nat.zero_le j))
    exact (d.adapted j i).indicator (F.mono h _ hA)
  mem j i := (d.mem j i).indicator (F.le _ _ hA).nullMeasurableSet

end AnyRank.Caps
#print axioms AnyRank.Caps.join_input

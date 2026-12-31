import MPCross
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


inductive Simple (W : Driver P F R) : (Fin R.width → Time P) → Random P → Prop
  | zero : Simple W 0 0
  | atom {s t : ℝ≥0} (i : Fin R.width) (x : Coef P F s) (h : s ≤ t) :
      Simple W (Pi.single i (x.box t)) (out W i x h)
  | sub {c d v w} : Simple W c v → Simple W d w → Simple W (c - d) (v - w)

variable {W : Driver P F R} {c d : Fin R.width → Time P} {v w : Random P}

lemma Simple.add (h : Simple W c v) (k : Simple W d w) : Simple W (c+d) (v+w) := by
  simpa using h.sub (Simple.zero.sub k)

lemma Simple.sum {α : Type*} (A : Finset α) (f : α → Fin R.width → Time P)
    (g : α → Random P) (h : ∀ a, Simple W (f a) (g a)) :
    Simple W (∑ a ∈ A, f a) (∑ a ∈ A, g a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (Simple.zero (W:=W))
  | @insert a A ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

lemma Simple.inner (h : Simple W c v) (k : Simple W d w) :
    ⟪v,w⟫ = ∑ i, ⟪c i,d i⟫ := by
  induction h with
  | zero => simp
  | sub _ _ ih ik => simp only [Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib,ih,ik]
  | @atom s t i x h =>
    induction k with
    | zero => simp
    | sub _ _ ih ik => simp only [Pi.sub_apply,inner_sub_right,Finset.sum_sub_distrib,ih,ik]
    | @atom a b j y l =>
      rw [cross W x y h l,Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      simp

theorem Simple.norm (h : Simple W c v) : ‖v‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using h.inner h

theorem sample (W : Driver P F R) (p : Sample R P F s t) : Simple W (input p) (value p W) := by
  let x : ℕ → Fin R.width → Fin R.width → Time P :=
    fun k i => Pi.single i (slab (p.time k) (p.time (k+1)) ((p.mem k i).toLp _))
  have h (k : ℕ) : Simple W (∑ i, x k i) (update p W k) := by
    apply Simple.sum
    intro i
    exact Simple.atom i ⟨p.b k i,p.adapted k i,p.mem k i⟩ (step p k)
  have e : input p = ∑ k ∈ Finset.range p.N, ∑ i, x k i := by
    ext1 i
    simp only [input,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hj
      simp [x,Pi.single_eq_of_ne (Ne.symm hj)]
    simp
  rw [e]
  exact Simple.sum _ _ _ h

#print axioms sample
#print axioms Simple.norm

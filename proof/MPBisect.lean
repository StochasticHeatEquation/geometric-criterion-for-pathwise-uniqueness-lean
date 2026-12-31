import Stopped13
import MPLoss
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP.Shared
open OrderChain.Rank (H)
open Refinement Refinement.Cross
open AnyRank.MP
set_option maxHeartbeats 1200000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R}
  {c k : Fin R.width → Time P} {v : Ω → H}

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
lemma midpoint_bounds (p : Sample R P F s t) (j : ℕ) :
    p.time j ≤ (p.time j + p.time (j+1)) / 2 ∧
    (p.time j + p.time (j+1)) / 2 ≤ p.time (j+1) := by
  constructor <;> rw [← NNReal.coe_le_coe] <;> push_cast <;>
    linarith [NNReal.coe_le_coe.mpr (step p j)]

def node (p : Sample R P F s t) (l : ℕ) : ℝ≥0 :=
  if l % 2 = 0 then p.time (l/2)
  else (p.time (l/2) + p.time (l/2+1)) / 2

lemma even_node (p : Sample R P F s t) (j : ℕ) :
    node p (2*j) = p.time j := by
  simp [node,show 2*j/2 = j by omega]

lemma odd_node (p : Sample R P F s t) (j : ℕ) :
    node p (2*j+1) = (p.time j + p.time (j+1)) / 2 := by
  simp [node,show (2*j+1)/2 = j by omega,show (2*j+1)%2 = 1 by omega]

def bisect (p : Sample R P F s t) : Sample R P F s t where
  N := 2*p.N
  time := node p
  mono := by
    apply monotone_nat_of_le_succ
    intro l
    obtain ⟨j,h|h⟩ : ∃ j, l = 2*j ∨ l = 2*j+1 := ⟨l/2, by omega⟩
    · rw [h,even_node,odd_node]
      exact (midpoint_bounds p j).1
    rw [h,show 2*j+1+1 = 2*(j+1) by omega,odd_node,even_node]
    exact (midpoint_bounds p j).2
  first := by simpa [node] using p.first
  last := (even_node p p.N).trans p.last
  b l i := p.b (l/2) i
  adapted l i := by
    apply (p.adapted (l/2) i).mono _ le_rfl
    apply F.mono
    unfold node
    split
    · exact le_rfl
    exact (midpoint_bounds p _).1
  mem l i := p.mem (l/2) i

lemma join_slab {u : ℝ≥0} (hl : s ≤ u) (hr : u ≤ t) (x : Random P) :
    slab s u x + slab u t x = slab s t x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (slab s u x) (slab u t x),
    slab_ae s u x,slab_ae u t x,slab_ae s t x] with r he h₁ h₂ h₃
  rw [he,Pi.add_apply,h₁,h₂,h₃]
  have h1 := NNReal.coe_le_coe.mpr hl
  have h2 := NNReal.coe_le_coe.mpr hr
  simp only [indicator,mem_Ioc]
  split_ifs <;> first | simp | linarith
  all_goals grind

lemma sum_pairs {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), f j) =
      ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]

lemma bisect_eq (p : Sample R P F s t) (i : Fin R.width) :
    input (bisect p) i = input p i := by
  unfold input
  change (∑ j ∈ Finset.range (2*p.N), slab (node p j) (node p (j+1))
    ((p.mem (j/2) i).toLp _)) = _
  rw [sum_pairs]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2*j+1+1 = 2*(j+1) by omega,even_node,odd_node,even_node,
      show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega]
  exact join_slab (midpoint_bounds p j).1 (midpoint_bounds p j).2 _

def fine (p : Sample R P F s t) : ℕ → Sample R P F s t
  | 0 => p
  | n+1 => bisect (fine p n)

lemma fine_eq (p : Sample R P F s t) (n : ℕ) (i : Fin R.width) :
    input (fine p n) i = input p i := by
  induction n with
  | zero => rfl
  | succ n ih => exact (bisect_eq _ _).trans ih

def MeshBound (p : Sample R P F s t) (ε : ℝ) : Prop :=
  ∀ j < p.N, (p.time (j+1):ℝ) - p.time j ≤ ε

lemma fine_small (p : Sample R P F s t) (n : ℕ) :
    MeshBound (fine p n) ((t:ℝ) * (1/2:ℝ)^n) := by
  induction n with
  | zero =>
    intro j hj
    change j < p.N at hj
    simp only [fine,pow_zero,mul_one]
    exact (sub_le_self _ (p.time j).coe_nonneg).trans
      (NNReal.coe_le_coe.mpr ((p.mono (Nat.succ_le_of_lt hj)).trans p.last.le))
  | succ n ih =>
    intro l hl
    let a := fine p n
    change l < 2*a.N at hl
    change (node a (l+1):ℝ) - node a l ≤ _
    obtain ⟨j,h|h⟩ : ∃ j, l = 2*j ∨ l = 2*j+1 := ⟨l/2, by omega⟩
    · have hx : (a.time (j+1):ℝ) - a.time j ≤ (t:ℝ)*(1/2:ℝ)^n :=
        ih j (show j < a.N by omega)
      rw [h,odd_node,even_node,pow_succ]
      push_cast
      linarith
    have hx : (a.time (j+1):ℝ) - a.time j ≤ (t:ℝ)*(1/2:ℝ)^n :=
      ih j (show j < a.N by omega)
    rw [h,show 2*j+1+1 = 2*(j+1) by omega,even_node,odd_node,pow_succ]
    push_cast
    linarith

#print axioms fine_eq
#print axioms fine_small
end AnyRank.MP.Shared

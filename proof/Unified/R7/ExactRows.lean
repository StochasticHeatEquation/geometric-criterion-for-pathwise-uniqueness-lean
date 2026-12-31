import Unified.R7.SupportAll
noncomputable section
namespace L29Rows
open MeasureTheory Unified.Theory07 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Unified.Theory02 (Row evalRow Compatible)
open SHEUnified.Group24
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def unit (i : Fin 19) : Row := fun j => if i=j then 1 else 0
def expand (F : Row → ℝ) : Row := fun i => F (unit i)

theorem eval_add (c X Y : Row) : evalRow c (X+Y) = evalRow c X + evalRow c Y := by
  simp only [evalRow,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem eval_smul (c X : Row) (a : ℝ) : evalRow c (a • X) = a * evalRow c X := by
  simp only [evalRow,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem expand_exact {q p : ℝ} {F : Row → ℝ} (h : Rule q p F) (Y : Row) :
    evalRow (expand F) Y = F Y := by
  let f : Row →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := by
        intro X Z
        cases h <;> simp only [eval_add,Pi.add_apply] <;> ring
      map_smul' := by
        intro a X
        change F (a • X) = a * F X
        cases h <;> simp only [eval_smul,Pi.smul_apply,smul_eq_mul] <;> ring }
  have he : (∑ i : Fin 19, Y i • unit i) = Y := by
    funext i
    simp [Finset.sum_apply,unit]
  change (∑ i, f (unit i) * Y i) = f Y
  conv => rhs; rw [← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

def ExactLines (a : IntegerRow) (I : Fin 19 → Interval) :=
  (∀ i, (I i).lo = 0 → a i ≤ 0) ∧
  (∀ j, (I j).lo < 0 → a j < 0) ∧
  ∀ i j, 0 < (I i).lo → (I j).lo < 0 → a j*(I i).lo ≤ a i*(I j).lo

theorem lines {a : IntegerRow} {I : Fin 19 → Interval} (h : ExactLines a I) :
    Compatible (castRow a) (loRow I) := by
  unfold Compatible castRow loRow
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh := (div_eq_zero_iff.mp hi).resolve_right scale_pos.ne'
    exact_mod_cast h.1 i (by exact_mod_cast hh)
  · intro j hj
    have he := (div_lt_iff₀ scale_pos).mp hj
    rw [zero_mul] at he
    exact div_pos_of_neg_of_neg (by exact_mod_cast h.2.1 j (by exact_mod_cast he)) hj
  · intro i j hi hj
    have he := (div_lt_iff₀ scale_pos).mp hj
    have hf := (lt_div_iff₀ scale_pos).mp hi
    rw [zero_mul] at he hf
    have hk := h.2.2 i j (by exact_mod_cast hf) (by exact_mod_cast he)
    rw [div_le_iff₀ hi,← mul_div_right_comm,le_div_iff_of_neg hj,
      ← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right scale_pos]
    exact_mod_cast hk

def ExactRow (q p : ℝ) (a : IntegerRow) : Prop :=
  (∀ i, a i = 0) ∨
    ∃ (F : Row → ℝ) (I : Fin 19 → Interval), Rule q p F ∧
      (∀ i, Trace (I i) (expand F i)) ∧ ExactLines a I

theorem cert_support_exact {i : ℕ} (hi : i < 35) (rows : List IntegerRow)
    (tests : ∀ a ∈ rows, ExactRow (bottom i) (top i) a)
    {n : ℝ → ℝ} (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    {β : ℝ} (hl : bottom i ≤ β) (hu : β ≤ top i) :
    Unified.Theory06.Bounds (R7Support.vec n β) ∧
    ∀ a ∈ rows, evalRow (castRow a) (actualY n β) ≤ 0 := by
  apply cert_support hi rows _ hn hm hl hu
  intro a ha
  rcases tests a ha with h|⟨F,I,hr,ht,hc⟩
  · exact Or.inl h
  exact Or.inr ⟨F,expand F,I,hr,expand_exact hr,ht,lines hc⟩

#print axioms expand_exact
#print axioms lines
#check cert_support_exact
#print axioms cert_support_exact
end L29Rows

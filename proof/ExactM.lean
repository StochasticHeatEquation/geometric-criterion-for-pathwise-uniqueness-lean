import Bound19
noncomputable section
namespace CertLiteral
open CertBoxes Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev Key := (Fin 9 ⊕ Fin 9 ⊕ Fin 8) × Fin 20
def value (b : Box) (t : Key) : ℝ :=
  |Sum.elim (A19 b) (Sum.elim (DA19 b) (J19 b)) t.1 t.2.val|
def M (b : Box) := max 1 (univ.sup' (univ_nonempty : (univ : Finset Key).Nonempty) (value b))
theorem M_spec (b : Box) (r : ℝ) :
    M b ≤ r ↔ 1 ≤ r ∧ (∀ k, Bd (A19 b k) r ∧ Bd (DA19 b k) r) ∧
      ∀ k, Bd (J19 b k) r := by
  unfold M
  rw [max_le_iff,sup'_le_iff]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h, fun k => ⟨fun i hi => ?_,fun i hi => ?_⟩,fun k i hi => ?_⟩
    · exact f (.inl k,⟨i,by omega⟩) (mem_univ _)
    · exact f (.inr (.inl k),⟨i,by omega⟩) (mem_univ _)
    · exact f (.inr (.inr k),⟨i,by omega⟩) (mem_univ _)
  · rintro ⟨h,f,g⟩
    refine ⟨h,?_⟩
    rintro ⟨k,i⟩ _
    rcases k with k|k|k
    · exact (f k).1 i.val (by omega)
    · exact (f k).2 i.val (by omega)
    · exact g k i.val (by omega)
theorem M_bounds (n : ℕ) (hn : n < 35) : 1 ≤ M (box n) ∧ M (box n) ≤ 285000 := by
  refine ⟨le_max_left _ _,(M_spec _ _).mpr ⟨by norm_num,fun k => ?_,quotient_bd n hn⟩⟩
  obtain ⟨a,b⟩ := (full_bd n hn).1 k
  exact ⟨fun i hi => (a i hi).trans (by norm_num),fun i hi => (b i hi).trans (by norm_num)⟩

theorem exact_order16 (i : ℕ) (hi : i < 35) :
    32768*M (box i)*((((Xhi (box i):ℝ)-Xlo (box i))/3000000)/1.12)^16 ≤ 1/10^6 ∧
    6*32768*M (box i)*(((((box i).hi:ℝ)-(box i).lo)/1000)/3.2)^16 ≤ 1/10^6 := by
  obtain ⟨a,b⟩ := M_bounds i hi
  exact order16 i hi (by linarith) (by linarith)
#print axioms M_spec
#print axioms M_bounds
#print axioms exact_order16
end CertLiteral

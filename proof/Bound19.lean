import ExactLists
noncomputable section
namespace CertLiteral
open CertSign CertBoxes
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
def Bd (a : ℕ → ℝ) (m : ℝ) := ∀ i ≤ 19, |a i| ≤ m

theorem c_bd (n : ℕ) (hn : n < 35) (k : ℕ) : Bd (c (box n) k) 7 := by
  have h := List.all_eq_true.mp checked n (List.mem_range.mpr hn)
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro i _
  unfold c
  split
  · cases he : (box n).data[18*k+i]? with
    | none => norm_num
    | some z =>
      have hh := h.2 z (List.mem_of_getElem? he)
      have hz : |(z:ℝ)| ≤ 7*2^38 := by
        rw [← Int.cast_abs,← Int.natCast_natAbs]
        exact_mod_cast hh
      simp only [Option.getD_some,abs_div,abs_of_pos (show (0:ℝ)<2^38 by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr hz
  · norm_num

theorem pair {x y u w a b m : ℝ} (_hm : 0 ≤ m)
    (hx : |x| ≤ 19) (hy : |y| ≤ 19) (hu : |u| ≤ 19) (hw : |w| ≤ 25)
    (ha : |a| ≤ m) (hb : |b| ≤ m) : |x*u*a+y*w*b| ≤ 19*19*m+19*25*m := by
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  gcongr

def Mode (A B : ℝ) := (A=1 ∧ B=0) ∨ (A=0 ∧ B= -1)
theorem two_bd {a : ℕ → ℝ} (ha : Bd a 7) {A B C E : ℝ}
    (h : Mode A B) (g : Mode C E) : Bd (lift18 (lift17 a A B) C E) 15000 := by
  have t : Bd (lift17 a A B) 330 := by
    intro i hi
    have p : (i:ℝ) ≤ 19 := by exact_mod_cast hi
    have q : 0 ≤ (i:ℝ) := by positivity
    unfold lift17 coef
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<18),div_le_iff₀ (by norm_num)]
    refine (pair (by norm_num) ?_ ?_ ?_ ?_ (ha i hi) (ha (i-1) (by omega))).trans (by norm_num)
    all_goals rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith
  intro i hi
  have p : (i:ℝ) ≤ 19 := by exact_mod_cast hi
  have q : 0 ≤ (i:ℝ) := by positivity
  unfold lift18 coefB
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<19),div_le_iff₀ (by norm_num)]
  refine (pair (by norm_num) ?_ ?_ ?_ ?_ (t i hi) (t (i-1) (by omega))).trans (by norm_num)
  all_goals rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem full_bd (n : ℕ) (hn : n < 35) :
    (∀ k, Bd (A19 (box n) k) 15000 ∧ Bd (DA19 (box n) k) 15000) ∧
    ∀ k, Bd (before (box n) k) 15000 := by
  have b (k) : Bd (base (c (box n) k)) 15000 :=
    two_bd (c_bd n hn k) (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  have f (k) : Bd (first (c (box n) k)) 15000 :=
    two_bd (c_bd n hn k) (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  have s (k) : Bd (second (c (box n) k)) 15000 :=
    two_bd (c_bd n hn k) (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩)
  constructor <;> intro k <;> fin_cases k <;> simp [A19,DA19,before,b,f,s]
#print axioms full_bd
theorem quotient_bd (n : ℕ) (hn : n < 35) (k : Fin 8) : Bd (J19 (box n) k) 285000 := by
  intro i hi
  unfold J19 quot
  by_cases e : i = 19
  · subst i; norm_num
  have p : (i:ℝ) ≤ 19 := by exact_mod_cast hi
  have q : 0 ≤ (i:ℝ) := by positivity
  have h : |(19-(i:ℝ))/(i+1)| ≤ 19 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
    linarith
  rw [abs_mul]
  exact (mul_le_mul h ((full_bd n hn).2 k (i+1) (by omega)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
#print axioms quotient_bd
end CertLiteral

import Old104SemanticControls
noncomputable section
namespace Old104Semantic
open CertDot CertTree Unified.Local19
def F : ℤ := Unified.Theory07.Grid.Fixed.S
theorem F_pos : 0 < F := by unfold F Unified.Theory07.Grid.Fixed.S; positivity
theorem realS : CertDot.S = (F:ℝ) := by simp only [CertDot.S,F,Unified.Theory07.Grid.Fixed.S,Int.cast_pow,Int.cast_ofNat]
def divUnit : ℤ := 2^186
theorem divUnit_pos : 0 < divUnit := by unfold divUnit; positivity
abbrev up := Unified.Theory07.Grid.Fixed.up
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000
set_option maxRecDepth 1024

theorem floor_ediv (a b : ℤ) (hb : 0 < b) :
    ⌊(a : ℝ)/(b : ℝ)⌋ = a/b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (le_div_iff₀ hb').mpr (Unified.Theory07.Grid.Fixed.floor_bound a hb)
  · apply (div_lt_iff₀ hb').mpr
    have hm := Int.emod_lt_of_pos a hb
    have he := Int.ediv_mul_add_emod a b
    have hh : a < (a/b+1)*b := by nlinarith
    exact_mod_cast hh

theorem ceil_up (a b : ℤ) (hb : 0 < b) :
    ⌈(a : ℝ)/(b : ℝ)⌉ = up a b := by
  have h := floor_ediv (-a) b hb
  rw [Int.cast_neg,neg_div,Int.floor_neg] at h
  have hh := congrArg Neg.neg h
  simpa [up,Unified.Theory07.Grid.Fixed.up] using hh

/-- Literal old Nonzero.allowance and signed division at final amplitude dot. -/
theorem old_dot_enclosed {n : ℕ} {x y : Fin n → ℝ}
    {a b : Fin n → Cell} {A B e f : ℤ}
    (ha : ∀ i, Holds (a i) (x i)) (hb : ∀ i, Holds (b i) (y i))
    (hc : ∀ i, |(a i).center| ≤ A) (hd : ∀ i, |(b i).center| ≤ B)
    (he : ∀ i, (a i).radius ≤ e) (hf : ∀ i, (b i).radius ≤ f) :
    Holds ⟨center a b / F, 1 + up (cost n A B e f) F⟩
      (∑ i, x i*y i) := by
  have h := CertDot.prod_mem ha hb hc hd he hf
  have p : 0 < F := F_pos
  unfold CertDot.prod at h
  rw [realS,floor_ediv _ _ p,ceil_up _ _ p] at h
  simpa [add_comm] using h

/-- The ordinary Upper guard is precisely the old integer ceil by 2^186. -/
theorem old_top (z rad : ℤ) :
    CertDot.top ⟨z/F,rad⟩ = up (z/F+rad) divUnit := by
  unfold CertDot.top
  dsimp
  have he : (2:ℝ)^38*(((z/F:ℤ):ℝ)+rad)/CertDot.S =
      (((z/F+rad:ℤ):ℝ)/(divUnit:ℝ)) := by
    have hS : (CertDot.S : ℝ) = (2:ℝ)^38 * (2:ℝ)^186 := by
      unfold CertDot.S
      rw [← pow_add]
    have hd : (divUnit:ℝ) = (2:ℝ)^186 := by simp only [divUnit,Int.cast_pow,Int.cast_ofNat]
    rw [hS, hd, Int.cast_add]
    apply mul_div_mul_left
    positivity
  rw [← mul_div_assoc,he]
  exact ceil_up (z/F+rad) divUnit divUnit_pos

/-- One exact old scalar root point is a current Upper point after guard and allowance mapping. -/
theorem old_finish_upper {X Y : Panel} {M V x : ℝ}
    {j : ℕ} {z rad charge deduction extra : ℤ}
    (h : Holds ⟨z/F,rad⟩ x)
    (hadj : adj X Y M = charge-deduction)
    (hv : ⌈2^38*V⌉ ≤ extra) :
    ⌈2^38*x⌉ + adj X Y M + ⌈2^38*V⌉ + (if j=0 then 1024 else 0) ≤
      up (z/F+rad) divUnit + (charge-deduction) + extra + (if j=0 then 1024 else 0) := by
  have ht := CertDot.top_mem h
  rw [old_top] at ht
  rw [hadj]
  exact add_le_add (add_le_add (add_le_add ht le_rfl) hv) le_rfl

#print axioms floor_ediv
#print axioms ceil_up
#print axioms old_dot_enclosed
#print axioms old_top
#print axioms old_finish_upper
end Old104Semantic
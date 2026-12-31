import G04TangentBase

noncomputable section
namespace L18Link19.Direct.TangentProof
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open SHEUnified.Group24 Unified.Theory07
set_option maxRecDepth 12000
set_option maxHeartbeats 220000
attribute [local irreducible] Joint104.Power.power? Joint104.Literal.Fixed.divInt Joint104.Literal.Fixed.mul Joint104.Literal.Fixed.divide Joint104.Literal.Fixed.one Joint104.Shift.intercept Joint104.Shift.Bound.N
set_option exponentiation.threshold 1024

def slopeChoice (l : ℕ) (x : Shift.Bound) (k : ℤ) : I :=
  if l = 0 ∧ k*x.d < (x.n:ℤ)*68719476736 then x.N else Shift.rat k (68719476736)

def slopeRat (l : ℕ) (x : Shift.Bound) (k : ℤ) : ℚ :=
  if l = 0 ∧ k*x.d < (x.n:ℤ)*68719476736 then (x.n:ℚ)/x.d else (k:ℚ)/68719476736

theorem slope_mem (l : ℕ) (x : Shift.Bound) (k : ℤ) (hd : 0 < x.d) :
    Mem (slopeChoice l x k) (slopeRat l x k) := by
  by_cases h : l = 0 ∧ k*x.d < (x.n:ℤ)*68719476736
  · rw [slopeChoice,slopeRat,if_pos h,if_pos h,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    exact boundN_mem hd
  · rw [slopeChoice,slopeRat,if_neg h,if_neg h,Rat.cast_div,Rat.cast_intCast]
    have e : ((68719476736:ℚ):ℝ) = ((68719476736:ℤ):ℝ) := by norm_cast
    rw [e]
    exact rat_mem (a:=k) (q:=68719476736) (by decide)

theorem clamp (x : Shift.Bound) (k : ℤ) (hd : 0 < x.d) :
    (x.n:ℝ)/x.d ≤ (slopeRat 0 x k:ℝ) := by
  unfold slopeRat
  split
  · simp
  · rename_i h
    simp only [true_and,not_lt] at h
    simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
    have hD : (0:ℝ) < x.d := by exact_mod_cast hd
    have hK : (x.n:ℝ)*68719476736 ≤ (k:ℝ)*x.d := by exact_mod_cast h
    rw [div_le_div_iff₀ hD (by positivity)]
    exact hK

/-- Every kept tangent is exactly a rational slope with both charge enclosures.
The selected trial value itself need not be semantically interpreted. -/
theorem tangent_mem (H : PowerSound) {l u : ℕ} {x y : Shift.Bound} {t : I} {p : I × I}
    (hx : 0 < x.d) (hy : 0 < y.d) (ht : Shift.tangent l u x y t = some (some p)) :
    ∃ s : ℚ, 0 < (s:ℝ) ∧ (l=0 → (x.n:ℝ)/x.d ≤ s) ∧ Mem p.1 s ∧
      Mem p.2 (max (R7Shift.charge s ((x.n:ℝ)/x.d) ((l:ℝ)/1000))
                   (R7Shift.charge s ((y.n:ℝ)/y.d) ((u:ℝ)/1000))) := by
  unfold Shift.tangent at ht
  simp [guard,Option.bind_eq_some_iff] at ht
  obtain ⟨_,a,_,ht⟩ := ht
  let k := up (mul (mul y.N (divide one (add one (Power.beta u)))) a).hi 392318858461667547739736838950479151006397215279002157056
  let s := slopeChoice l x k
  change (if s.hi ≤ 0 then some none else
    (if 0 < s.lo then some () else none).bind fun _ =>
      (Shift.intercept l x s).bind fun a =>
        (Shift.intercept u y s).bind fun b =>
          if 10*S < (Entropy.upper a b).lo then some none else some (some (s,Entropy.upper a b))) = some (some p) at ht
  split at ht
  · simp at ht
  · simp [Option.bind_eq_some_iff] at ht
    obtain ⟨hs,a,ha,b,hb,ht⟩ := ht
    split at ht
    · simp at ht
    · simp only [Option.some.injEq] at ht
      subst p
      have hmem := slope_mem l x k hx
      exact ⟨slopeRat l x k,mem_pos hmem hs,fun hl => by subst l; exact clamp x k hx,hmem,
        max_mem (intercept_mem H hx hmem ha) (intercept_mem H hy hmem hb)⟩

#print axioms slope_mem
#print axioms clamp
end L18Link19.Direct.TangentProof
end

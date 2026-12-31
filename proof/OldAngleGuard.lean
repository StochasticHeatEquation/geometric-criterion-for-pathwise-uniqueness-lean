import OldAngleExtent

/-! Ordinary scalar and denominator conversions for the historical angular table.
The guard stores the five family entries and two output fractions over one
integer denominator. Both endpoints of its directed rounding are preserved. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Family where
  flag : ℕ
  q : ℤ
  b : ℤ
  w : ℤ
  a : ℤ
  b0 : ℤ
  lam : ℤ

structure Entry where
  out : Theory05.Table.Angle
  eps : ℕ
  ed : ℕ

structure Guard where
  j : ℕ
  family : ℕ
  flag : ℕ
  q : ℤ
  b : ℤ
  w : ℤ
  a : ℤ
  b0 : ℤ
  lam : ℤ
  n : ℤ
  eps : ℤ

def guardOf (x : Entry) (g : Family) : Guard :=
  let k := (x.out.nd : ℤ)*x.ed
  ⟨x.out.j,x.out.family,g.flag,g.q*k,g.b*k,g.w*k,g.a*k,g.b0*k,g.lam*k,
    x.out.n*g.q*x.ed,x.eps*g.q*x.out.nd⟩

def Allowed (x : Entry) (g : Family) : Prop :=
  g.flag ≤ 1 ∧ 0 < g.q ∧ 0 ≤ g.b ∧ g.b < g.q ∧ -g.q < g.w ∧
  0 < g.lam ∧ 0 < x.ed ∧
  (0 < g.b ∧ 0 < x.out.j →
    (100*g.q + 100*max g.a 0 + 74*max g.b0 0)*x.ed ≤
      400*112^2*(g.q-g.b)*x.eps)

/-- The old and current angular scalar tests use the identical integer constant. -/
def Scalar (x : Theory05.Table.Angle) : Prop :=
  let phi : ℕ := 10755462602894080930855595780475234030867958995870783190309622192978
  x.j ≤ 500 ∧ 0 < x.n ∧ 0 < x.nd ∧ 0 < x.ad ∧
  (if x.s = 0 then x.a*x.nd < x.n*x.ad else
   0 < x.j ∧ 0 < x.a ∧
   (x.a*x.nd)^(1000+x.j) * (phi*x.s)^x.j <
   (x.n*x.ad)^(1000+x.j) * (2^277)^x.j)

theorem scalar_iff (x : Theory05.Table.Angle) :
    Scalar x ↔ Theory05.Table.Scalar x := Iff.rfl

def Least (j i p : ℕ) : Prop :=
  p ≤ 2^28 ∧ (i^(1000+j)*2^(28*j) ≤ p^j*8192^(1000+j)) ∧
    ∀ q : ℕ, i^(1000+j)*2^(28*j) ≤ q^j*8192^(1000+j) → p ≤ q

theorem least_meets {j i p : ℕ} (h : Least j i p) : Theory05.meets j i p := h.2.1

theorem least_eq_power {j i p : ℕ} (hi : i ≤ 8192) (h : Least j i p) :
    p = L29Grid.powers j i := by
  obtain ⟨_,hm,hl⟩ := L29Grid.least_power j i hi
  exact le_antisymm (h.2.2 _ hm) (le_of_not_gt fun hp => hl p hp (least_meets h))

theorem powers_ok {j : ℕ} {f : ℕ → ℕ}
    (h : 0 < j → ∀ i ≤ 8192, Least j i (f i)) :
    0 < j → ∀ i ≤ 8192, Theory05.meets j i (f i) :=
  fun hj i hi => least_meets (h hj i hi)

private theorem floor_iff {a b : ℤ} (hb : 0 < b) (z : ℤ) :
    z ≤ a/b ↔ (z:ℝ) ≤ (a:ℝ)/b := by
  rw [Int.le_ediv_iff_mul_le hb, le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  norm_cast

private theorem floor_eq {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (h : (a:ℝ)/b = (c:ℝ)/d) : a/b = c/d := by
  have eq (z : ℤ) : z ≤ a/b ↔ z ≤ c/d := by rw [floor_iff hb, floor_iff hd, h]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

/-- Integer endpoints agree even for negative numerators or unreduced fractions. -/
theorem rat_congr {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (h : (a:ℝ)/b = (c:ℝ)/d) : rat a b = rat c d := by
  have he : ((a*S:ℤ):ℝ)/b = ((c*S:ℤ):ℝ)/d := by
    rw [Int.cast_mul, Int.cast_mul, mul_div_right_comm, h, mul_div_right_comm]
  have hn : ((-(a*S):ℤ):ℝ)/b = ((-(c*S):ℤ):ℝ)/d := by
    rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, he]
  simp only [rat,point,up,floor_eq hb hd he,floor_eq hb hd hn]

theorem rat_eq_ri {a b : ℤ} {r : ℚ} (hb : 0 < b)
    (h : (a:ℝ)/b = (r:ℝ)) : rat a b = L29Grid.ri r := by
  apply rat_congr hb (by exact_mod_cast r.den_pos : 0 < (r.den:ℤ))
  rw [Int.cast_natCast, ← Rat.cast_def, h]

def key (g : Family) : L29Grid.Key :=
  ⟨(g.b:ℚ)/g.q,(g.w:ℚ)/g.q,(g.a:ℚ)/g.q,(g.b0:ℚ)/g.q,(g.lam:ℚ)/g.q⟩

def epsilon (x : Entry) : ℚ := (x.eps:ℚ)/x.ed

structure Fractions (x : Entry) (g : Family) : Prop where
  pos : 0 < (guardOf x g).q
  b : ((guardOf x g).b:ℝ)/(guardOf x g).q = ((key g).b:ℝ)
  w : ((guardOf x g).w:ℝ)/(guardOf x g).q = ((key g).w:ℝ)
  a : ((guardOf x g).a:ℝ)/(guardOf x g).q = ((key g).a:ℝ)
  B : ((guardOf x g).b0:ℝ)/(guardOf x g).q = ((key g).B:ℝ)
  l : ((guardOf x g).lam:ℝ)/(guardOf x g).q = ((key g).l:ℝ)
  n : ((guardOf x g).n:ℝ)/(guardOf x g).q = L29Grid.N x.out
  eps : ((guardOf x g).eps:ℝ)/(guardOf x g).q = (epsilon x:ℝ)

variable {x : Entry} {g : Family}

theorem fractions (ha : Allowed x g) (hs : Scalar x.out) : Fractions x g := by
  have hq := ha.2.1
  have hn := hs.2.2.1
  have he := ha.2.2.2.2.2.2.1
  have hq' : 0 < (g.q:ℝ) := by exact_mod_cast hq
  have he' : 0 < (x.ed:ℝ) := by exact_mod_cast he
  have hn' : 0 < (x.out.nd:ℝ) := by exact_mod_cast hn
  have h (v : ℤ) : ((v*((x.out.nd:ℤ)*x.ed):ℤ):ℝ)/((g.q*((x.out.nd:ℤ)*x.ed):ℤ):ℝ)
      = (((v:ℚ)/g.q:ℚ):ℝ) := by
    push_cast
    exact mul_div_mul_right _ _ (by positivity)
  refine ⟨?_,h _,h _,h _,h _,h _,?_,?_⟩
  · dsimp [guardOf]
    positivity
  · dsimp [guardOf,L29Grid.N]
    push_cast
    field_simp
  · dsimp [guardOf,epsilon]
    push_cast
    field_simp

theorem active_iff (ha : Allowed x g) :
    L29Grid.active (key g) x.out.j ↔ 0 < g.b ∧ 0 < x.out.j := by
  have hq : (0:ℝ) < g.q := by exact_mod_cast ha.2.1
  simp only [L29Grid.active,key,Rat.cast_div,Rat.cast_intCast]
  rw [lt_div_iff₀ hq,zero_mul]
  norm_cast

theorem scaled_active_iff (ha : Allowed x g) (hs : Scalar x.out) :
    L29Grid.active (key g) x.out.j ↔
      0 < (guardOf x g).b ∧ 0 < (guardOf x g).j := by
  have h := fractions ha hs
  have hq : (0:ℝ) < (guardOf x g).q := by exact_mod_cast h.pos
  rw [L29Grid.active,← h.b,lt_div_iff₀ hq,zero_mul]
  exact and_congr (by norm_cast) Iff.rfl

end L29Grid.OldAngleSemantic.GuardBridge

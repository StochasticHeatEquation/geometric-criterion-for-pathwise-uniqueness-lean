import Amplitude4
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOrdinary
noncomputable section
namespace CertPaper
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def maxI (a b : Interval) : Interval := ⟨max a.lo b.lo,max a.hi b.hi⟩
theorem max_mem {a b : Interval} {x y : ℝ} (ha : inside a x) (hb : inside b y) :
    inside (maxI a b) (max x y) := by
  rw [scaled] at *
  unfold maxI
  dsimp only
  rw [Int.cast_max,Int.cast_max,max_mul_of_nonneg _ _ scale_pos.le]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def endpoints (u v : Interval) : Interval := ⟨u.lo,v.hi⟩
theorem increasing {a l r : Interval} {x : ℝ} (f : ℝ → ℝ) (h : inside a x)
    (m : MonotoneOn f (Set.Icc ((a.lo:ℝ)/S) ((a.hi:ℝ)/S)))
    (hl : inside l (f ((a.lo:ℝ)/S))) (hr : inside r (f ((a.hi:ℝ)/S))) :
    inside (endpoints l r) (f x) := by
  have h' := ends h
  have le := h'.1.trans h'.2
  rw [scaled] at hl hr ⊢
  exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right (m ⟨le_rfl,le⟩ h' h'.1) scale_pos.le),
    (mul_le_mul_of_nonneg_right (m h' ⟨le,le_rfl⟩ h'.2) scale_pos.le).trans hr.2⟩

structure Rules : Prop where
  rational : ∀ a b : ℤ, 0 < b → inside (rat a b) ((a:ℝ)/b)
  plus : ∀ {x y a b}, inside a x → inside b y → inside (add a b) (x+y)
  minus : ∀ {x y a b}, inside a x → inside b y → inside (sub a b) (x-y)
  corners : ∀ {x y a b}, inside a x → inside b y → inside (mul a b) (x*y)
  maximum : ∀ {x y a b}, inside a x → inside b y → inside (maxI a b) (max x y)
  posInv : ∀ {a x}, inside a x → 0 < a.lo → inside (inv a) x⁻¹
  negInv : ∀ {a x}, inside a x → a.hi < 0 → inside (neg (inv (neg a))) x⁻¹
  intDiv : ∀ {a x}, inside a x → ∀ {k : ℤ}, 0 < k → inside (divInt a k) (x/(k:ℝ))
  sqrt : ∀ {a x}, inside a x → 0 ≤ a.lo → inside (root a) (Real.sqrt x)
  natPow : ∀ {a x}, inside a x → ∀ n : ℕ, inside (naturalPower a n) (x^n)
  pow : ∀ {a b x y}, inside a x → inside b y → 0 < a.lo →
    inside (Lanes.expI (mul (Lanes.logI a) b)) (x^y)
  log : ∀ {a x}, inside a x → 0 < a.lo → inside (Lanes.logI a) (Real.log x)
  down : ∀ {a x}, inside a x → 0 < a.lo → inside (CertDown.logI a) (Real.log x)
  exp : ∀ {a x}, inside a x → inside (Lanes.expI a) (Real.exp x)
  expWide : ∀ b, ∀ {a x}, inside a x → inside (CertDown.wideI b a) (Real.exp x)
  atan : ∀ {a x}, inside a x → okAtan a = true → inside (atanGrid a) (Real.arctan x)
  atanNeg : ∀ {a x}, inside a x → okAtan (neg a) = true →
    inside (neg (atanGrid (neg a))) (Real.arctan x)
  pi : inside piGrid Real.pi
  cos : ∀ {u x}, inside u x → |x| ≤ 4 → inside (widen (cosH u 52 0)) (Real.cos x)
  charge {n : ℕ} (x y a b : Fin n → ℝ) {A B e f δ z : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B)
    (hx : ∀ i, |x i - a i| ≤ e) (hy : ∀ i, |y i - b i| ≤ f)
    (hz : |(∑ i, a i * b i) - z| ≤ δ) :
    |(∑ i, x i * y i) - z| ≤ n * (e*B + A*f + e*f) + δ
  shared {n : ℕ} (x y a b : Fin n → ℝ) {A B e f δ z : ℝ}
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |y i| ≤ B)
    (hx : ∀ i, |x i - a i| ≤ e) (hy : ∀ i, |y i - b i| ≤ f)
    (hz : |(∑ i, a i * b i) - z| ≤ δ) :
    |(∑ i, x i * y i) - z| ≤ n * (e*B + A*f) + δ

theorem arithmetic : Rules := by
  exact ⟨fun a _ h => rat_mem a h,add_mem,sub_mem,mul_mem,max_mem,inv_mem,negative_inv,
    divInt_mem,root_mem,naturalPower_mem,positive_power,Lanes.logI_mem,CertDown.logI_mem,
    Lanes.expI_mem,CertDown.wideI_mem,atanGrid_mem,negative_atan,piGrid_mem,literal_cosine,
    dot_charge,dot_charge_shared⟩
#print Rules
#print axioms increasing
#print axioms arithmetic
end CertPaper

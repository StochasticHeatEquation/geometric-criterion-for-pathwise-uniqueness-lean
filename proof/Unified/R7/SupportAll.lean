import Unified.R7.Catalogue
import CosHorner
noncomputable section
namespace L29Rows
open MeasureTheory Real Unified.Theory07 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Unified.Theory02 (Row evalRow Compatible)
open SHEUnified.Group24
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def maxI (a b : Interval) : Interval := ⟨max a.lo b.lo,max a.hi b.hi⟩

-- Inductively generated arithmetic traces. Constants have no dependency on the density.
inductive Trace : Interval → ℝ → Prop where
  | rat (r : ℚ) : Trace (L29Grid.ri r) (r:ℝ)
  | pi : Trace piGrid π
  | plus {a b x y} : Trace a x → Trace b y → Trace (add a b) (x+y)
  | minus {a b x y} : Trace a x → Trace b y → Trace (sub a b) (x-y)
  | negative {a x} : Trace a x → Trace (neg a) (-x)
  | times {a b x y} : Trace a x → Trace b y → Trace (mul a b) (x*y)
  | byInt {a x} (k : ℤ) : Trace a x → 0 < k → Trace (divInt a k) (x/k)
  | recip {a x} : Trace a x → 0 < a.lo → Trace (inv a) x⁻¹
  | recipNeg {a x} : Trace a x → a.hi < 0 → Trace (neg (inv (neg a))) x⁻¹
  | largest {a b x y} : Trace a x → Trace b y → Trace (maxI a b) (max x y)
  | sqrt {a x} : Trace a x → 0 ≤ a.lo → Trace (root a) (√x)
  | pow {a x} (n : ℕ) : Trace a x → Trace (CertOrdinary.naturalPower a n) (x^n)
  | rpow {a b x y} : Trace a x → Trace b y → 0 < a.lo →
      Trace (Lanes.expI (mul (Lanes.logI a) b)) (x^y)
  | logarithm {a x} : Trace a x → 0 < a.lo → Trace (Lanes.logI a) (log x)
  | exponential {a x} : Trace a x → Trace (Lanes.expI a) (exp x)
  | atan {a x} : Trace a x → okAtan a = true → Trace (atanGrid a) (arctan x)
  | atanNeg {a x} : Trace a x → okAtan (neg a) = true →
      Trace (neg (atanGrid (neg a))) (arctan x)
  | cosine {a x} : Trace a x → -(4*S) ≤ a.lo → a.hi ≤ 4*S →
      Trace (CertOrdinary.widen (CertOrdinary.cosH a 52 0)) (cos x)
  | monotone {a x} (f : ℝ → ℝ) (b c : Interval) : Trace a x → MonotoneOn f
      (Set.Icc ((a.lo:ℝ)/S) ((a.hi:ℝ)/S)) →
      Trace b (f ((a.lo:ℝ)/S)) → Trace c (f ((a.hi:ℝ)/S)) →
      Trace ⟨b.lo,c.hi⟩ (f x)

theorem sound {a : Interval} {x : ℝ} (h : Trace a x) : inside a x := by
  induction h with
  | rat r => exact L29Grid.ri_mem r
  | pi => exact piGrid_mem
  | plus _ _ h k => exact add_mem h k
  | minus _ _ h k => exact sub_mem h k
  | negative _ h => exact neg_mem h
  | times _ _ h k => exact mul_mem h k
  | byInt _ _ hk h => exact divInt_mem h hk
  | recip _ hp h => exact inv_mem h hp
  | recipNeg _ hn h => exact CertOrdinary.negative_inv h hn
  | largest _ _ h k =>
    rw [scaled] at h k ⊢
    simp only [maxI,Int.cast_max,max_mul_of_nonneg _ _ scale_pos.le]
    exact ⟨max_le_max h.1 k.1,max_le_max h.2 k.2⟩
  | sqrt _ hp h => exact root_mem h hp
  | pow n _ h => exact CertOrdinary.naturalPower_mem h n
  | rpow _ _ hp h k => exact CertOrdinary.positive_power h k hp
  | logarithm _ hp h => exact Lanes.logI_mem h hp
  | exponential _ h => exact Lanes.expI_mem h
  | atan _ hp h => exact atanGrid_mem h hp
  | atanNeg _ hp h => exact CertOrdinary.negative_atan h hp
  | @cosine a x _ hl hr h =>
    apply CertOrdinary.literal_cosine h
    rw [abs_le]
    have e := scaled.mp h
    constructor
    · rw [← mul_le_mul_iff_left₀ scale_pos]
      exact le_trans (by rw [neg_mul]; exact_mod_cast hl) e.1
    · rw [← mul_le_mul_iff_left₀ scale_pos]
      exact e.2.trans (by exact_mod_cast hr)
  | monotone f b c _ hm _ _ h k t =>
    have h' := ends h
    have hle := h'.1.trans h'.2
    apply scaled.mpr
    exact ⟨(scaled.mp k).1.trans (mul_le_mul_of_nonneg_right
      (hm (Set.left_mem_Icc.mpr hle) h' h'.1) scale_pos.le),
      (mul_le_mul_of_nonneg_right (hm h' (Set.right_mem_Icc.mpr hle) h'.2)
        scale_pos.le).trans (scaled.mp t).2⟩

abbrev IntegerRow := Fin 19 → ℤ
def castRow (a : IntegerRow) : Row := fun i => (a i:ℝ)
def loRow (I : Fin 19 → Interval) : Row := fun i => ((I i).lo:ℝ)/S

-- Exact expansion in nineteen independent formal columns, including column zero.
def PassRow (q p : ℝ) (a : IntegerRow) : Prop :=
  (∀ i, a i = 0) ∨
    ∃ (f : Row → ℝ) (c : Row) (I : Fin 19 → Interval), Rule q p f ∧
      (∀ Y, evalRow c Y = f Y) ∧ (∀ i, Trace (I i) (c i)) ∧ Compatible (castRow a) (loRow I)

def bottom (i : ℕ) : ℝ := ((CertBoxes.box i).lo:ℝ)/1000
def top (i : ℕ) : ℝ := ((CertBoxes.box i).hi:ℝ)/1000

theorem box_bounds {i : ℕ} (hi : i < 35) :
    0 ≤ bottom i ∧ bottom i < top i ∧ top i ≤ 1/2 := by
  have h := List.all_eq_true.mp CertBoxes.checked i (List.mem_range.mpr hi)
  simp only [CertBoxes.guards,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,_,hy,hp,_,_,_,_⟩ := h.1.1
  unfold bottom top
  have hy' : ((CertBoxes.box i).lo:ℝ) < (CertBoxes.box i).hi := by exact_mod_cast hy
  have hp' : ((CertBoxes.box i).hi:ℝ) ≤ 500 := by exact_mod_cast hp
  exact ⟨by positivity,by linarith,by linarith⟩

theorem cert_support {i : ℕ} (hi : i < 35) (rows : List IntegerRow)
    (tests : ∀ a ∈ rows, PassRow (bottom i) (top i) a)
    {n : ℝ → ℝ} (hn : Density n) (hm : Integrable (fun t => n t*t^2))
    {β : ℝ} (hl : bottom i ≤ β) (hu : β ≤ top i) :
    Unified.Theory06.Bounds (R7Support.vec n β) ∧
    ∀ a ∈ rows, evalRow (castRow a) (actualY n β) ≤ 0 := by
  obtain ⟨hq,hqp,hp⟩ := box_bounds hi
  refine ⟨R7Support.bounds hn hm (hq.trans hl) (hu.trans hp),
    CertSupport.support_list rows (actualY n β)
      (actualY_nonneg hn hm (hq.trans hl) (hu.trans hp)) ?_⟩
  intro a ha
  rcases tests a ha with h|⟨f,c,I,hr,he,ht,hc⟩
  · exact Or.inl h
  refine Or.inr ⟨loRow I,c,hc,fun j => (ends (sound (ht j))).1,?_⟩
  rw [he]
  exact valid hn hm hq hl hu hp (hq.trans_lt hqp) hr

#print axioms sound
#print axioms box_bounds
#check cert_support
#print axioms cert_support
end L29Rows

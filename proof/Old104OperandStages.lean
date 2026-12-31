import Old104CardinalNode
import Old104ScalarArithmetic

noncomputable section
namespace Old104Semantic
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed CertOrdinary
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

/-- Literal old Cardinal.reciprocal normalizes negative denominator first. -/
def legacyReciprocal (x : Interval) : Interval :=
  if x.hi < 0 then neg (inv (neg x)) else inv x

theorem legacyReciprocal_mem {x : ℝ} {a : Interval}
    (h : inside a x) (safe : a.hi < 0 ∨ 0 < a.lo) :
    inside (legacyReciprocal a) x⁻¹ := by
  unfold legacyReciprocal
  split
  next n => exact negative_inv h n
  next n => exact inv_mem h (safe.resolve_left n)

def legacyDelta (a b : Interval) := add a (neg b)

theorem legacyDelta_mem {a b : Interval} {x y : ℝ}
    (hx : inside a x) (hy : inside b y) :
    inside (legacyDelta a b) (x-y) := by
  exact sub_mem hx hy

/-- Old normalized cardinal products read the same finite list of other nodes. -/
def legacyFactors (u : Interval) (ys : List Interval) :=
  ys.foldl (fun z y => mul z (legacyDelta u y)) one

theorem fold_factors_mem {ι : Type} (ys : List ι) {f : ι → Interval}
    {g : ι → ℝ} (hs : ∀ j, inside (f j) (g j))
    {u a : Interval} {x z : ℝ}
    (hu : inside u x) (ha : inside a z) :
    inside (ys.foldl (fun w j => mul w (legacyDelta u (f j))) a)
      (z*(ys.map (fun j => x-g j)).prod) := by
  induction ys generalizing a z with
  | nil => simpa using ha
  | cons j js ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,←mul_assoc]
    exact ih (mul_mem ha (legacyDelta_mem hu (hs j)))

theorem legacyFactors_mem {ι : Type} (ys : List ι) {f : ι → Interval}
    {g : ι → ℝ} (hs : ∀ j, inside (f j) (g j))
    {u : Interval} {x : ℝ} (hu : inside u x) :
    inside (legacyFactors u (ys.map f)) ((ys.map (fun j => x-g j)).prod) := by
  unfold legacyFactors
  rw [List.foldl_map]
  simpa only [one_mul] using fold_factors_mem ys hs hu one_mem

/-- Literally old Cardinal.cardinalAt's product ratio, with old safe denominator. -/
theorem legacy_cardinal_mem {ι : Type} (ys : List ι) {f : ι → Interval}
    {g : ι → ℝ} (hs : ∀ j, inside (f j) (g j))
    {u v : Interval} {x y : ℝ} (hu : inside u x) (hv : inside v y)
    (safe : (legacyFactors v (ys.map f)).hi < 0 ∨
      0 < (legacyFactors v (ys.map f)).lo) :
    inside (mul (legacyFactors u (ys.map f))
      (legacyReciprocal (legacyFactors v (ys.map f))))
      ((ys.map (fun j => x-g j)).prod / (ys.map (fun j => y-g j)).prod) := by
  rw [div_eq_mul_inv]
  exact mul_mem (legacyFactors_mem ys hs hu)
    (legacyReciprocal_mem (legacyFactors_mem ys hs hv) safe)

/-- Actual old Bernstein cardinal-column single update. The multiplication
    order, signed reciprocal, and division by m are retained exactly. -/
def legacyLinearPoint (m i : ℤ) (lo hi a b : Interval) : Interval :=
  divInt (add (mul (mul (point (m-i)) a) lo) (mul (mul (point i) b) hi)) m

theorem legacyLinearPoint_mem {m i : ℤ} (hm : 0 < m)
    {lo hi a b : Interval} {l h x y : ℝ}
    (hl : inside lo l) (hh : inside hi h) (ha : inside a x) (hb : inside b y) :
    inside (legacyLinearPoint m i lo hi a b) ((((m-i:ℤ):ℝ)*x*l+(i:ℝ)*y*h)/(m:ℝ)) := by
  exact divInt_mem (add_mem
    (mul_mem (mul_mem (point_mem (m-i)) ha) hl)
    (mul_mem (mul_mem (point_mem i) hb) hh)) hm

/-- Original shared lower-center radius extracted from the same interval lists. -/
theorem seed_le_fold_max {α : Type} [LinearOrder α] (xs : List α) (seed : α) :
    seed ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left _ _).trans (ih _)

theorem le_fold_max {α : Type} [LinearOrder α] (xs : List α) (seed : α)
    (a : α) (ha : a ∈ xs) : a ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons,List.foldl_cons] at ha ⊢
    rcases ha with rfl|ha
    · exact (le_max_right _ _).trans (seed_le_fold_max bs _)
    · exact ih _ ha

def legacyWidth (xs : List (List Interval)) : ℤ :=
  (xs.flatMap fun row => row.map fun x => x.hi-x.lo).foldl max 0

def legacyMagnitude (xs : List (List Interval)) : ℕ :=
  (xs.flatMap fun row => row.map fun x => x.lo.natAbs).foldl max 0

theorem legacyCaps {xs : List (List Interval)} {row : List Interval}
    {a : Interval} (hr : row ∈ xs) (ha : a ∈ row) :
    a.hi-a.lo ≤ legacyWidth xs ∧ a.lo.natAbs ≤ legacyMagnitude xs := by
  constructor
  · apply le_fold_max
    exact List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  · apply le_fold_max
    exact List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

theorem legacyCell {xs : List (List Interval)} {row : List Interval}
    {a : Interval} {x : ℝ} (hr : row ∈ xs) (ha : a ∈ row) (hx : inside a x) :
    CertDot.Holds (CertDot.start a (legacyWidth xs)) x ∧
    a.lo.natAbs ≤ legacyMagnitude xs := by
  exact ⟨CertDot.start_mem hx (legacyCaps hr ha).1,(legacyCaps hr ha).2⟩

#print axioms legacyReciprocal_mem
#print axioms legacyDelta_mem
#print axioms legacyFactors_mem
#print axioms legacy_cardinal_mem
#print axioms legacyLinearPoint_mem
#print axioms legacyCaps
#print axioms legacyCell
end Old104Semantic
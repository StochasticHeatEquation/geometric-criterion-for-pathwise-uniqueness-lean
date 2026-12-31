import Unified.Theory02.Compare
noncomputable section
open MeasureTheory
namespace Unified.Theory02.Source

/-- Codes of the original base-31 alphabet in block five, before digit reduction. -/
def unpack : List ℕ → ℕ → ℕ → List ℕ
  | [], _, m => if m = 1 then [] else [0]
  | u :: us, n, m =>
    if u < 31 then (n + u*m) :: unpack us 0 1
    else unpack us (n + (u-31)*m) (31*m)

def unzig (z : ℕ) : ℤ :=
  if z%2 = 0 then (z/2 : ℕ) else -(((z+1)/2 : ℕ) : ℤ)

structure Record where
  choice : ℕ
  shift : ℕ
  digits : List ℕ
  packed : Packed

namespace Record

def pair (r : Record) := pairs[(r.choice-238)/2]?.getD (0,0)
def useK (r : Record) := r.choice % 2 == 1
def words (r : Record) := unpack r.digits 0 1

/-- The four active columns are given in ascending order in this subcatalogue. -/
def layout (r : Record) : Bool :=
  r.digits.all (· < 62) && match r.words with
  | [4,0,a,k,b,9,c,11,d] => k == (height r.useK).val && a != 0 && b != 0 && c != 0 && d != 0
  | _ => false

def raw (r : Record) (h : Fin 19) : ℤ :=
  if h = 0 then unzig (r.words[2]?.getD 0)
  else if h = height r.useK then unzig (r.words[4]?.getD 0)
  else if h = 9 then unzig (r.words[6]?.getD 0)
  else if h = 11 then unzig (r.words[8]?.getD 0)
  else 0

def row (r : Record) : Row := fun h => (r.raw h : ℝ)
def target (r : Record) := expression r.useK r.pair.1 r.pair.2

def checkAt (r : Record) (h : Fin 19) : Bool :=
  let a := signed 96 r.packed.coefficients h.val
  let L := signed 320 r.packed.lowers h.val
  let e := r.packed.exponent
  decide (r.raw h = a ∧ a*2^224 ≤ L*2^e ∧ L*2^e < (a+1)*2^224) &&
    testCol r.useK r.pair.1 r.pair.2 L h

def check (r : Record) : Bool :=
  decide (238 ≤ r.choice ∧ r.choice < 256 ∧ r.shift ≤ 42 ∧
    r.packed.exponent = 42-r.shift) && r.layout && (List.finRange 19).all r.checkAt

structure Verified (r : Record) : Prop where
  spec : 238 ≤ r.choice ∧ r.choice < 256 ∧ r.shift ≤ 42 ∧ r.packed.exponent = 42-r.shift
  layout : r.layout = true
  exactCol : ∀ h, r.raw h = signed 96 r.packed.coefficients h.val
  scaled : r.packed.scaled
  lower : ∀ h, r.packed.lower h ≤ r.target h

theorem sound {r : Record} (h : r.check = true) : Verified r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const, checkAt] at h
  obtain ⟨⟨hs,hl⟩,hc⟩ := h
  refine ⟨hs,hl,fun i => (hc i).1.1, ⟨by positivity, ?_⟩, fun i => compare (hc i).2⟩
  exact fun i hi => (hc ⟨i,hi⟩).1.2

theorem Verified.columns {r : Record} (h : Verified r) (i : Fin 19) :
    r.row i ≤ (2:ℝ)^r.packed.exponent * r.packed.lower i ∧
    r.packed.lower i ≤ r.target i := by
  refine ⟨?_,h.lower i⟩
  have hc := (Int.cast_le (R := ℝ)).mpr (h.scaled.2 i.val i.isLt).1
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hc
  unfold row Packed.lower
  rw [h.exactCol, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((2:ℝ)^r.packed.exponent)]
  exact hc

theorem Verified.nonpos {r : Record} (h : Verified r)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℝ → ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    {Y : Row} (hy : ∀ i, 0 ≤ Y i) (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy ell μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ) :
    evalRow r.row Y ≤ 0 := by
  apply transfer (L := r.packed.lower) (c := r.target)
    ⟨2^r.packed.exponent, by positivity, fun i => (h.columns i).1⟩ h.lower hy
  have he := actualRows (by norm_num [ell] : 0 < ell) hn hn0 hμ h0 hD hC hG hT
    (adjA (matrix r.useK) r.pair.1 r.pair.2) (adjB (matrix r.useK) r.pair.1 r.pair.2)
  unfold target expression
  cases hb : r.useK
  · rw [hb] at he
    exact he.1
  · rw [hb] at he
    exact he.2

#print axioms sound
#print axioms Verified.columns
#print axioms Verified.nonpos
end Record
end Unified.Theory02.Source

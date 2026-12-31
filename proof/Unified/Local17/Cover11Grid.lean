/- Isolated namespace replay of 319eebf3067019cdabd3b2f33f49956da11406df:Unified/Theory11/SpectralCover.lean. -/
import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Open windows in spectral-proof, with both endpoints of the target retained. -/
noncomputable section
open MeasureTheory Set SheTheorem

namespace Unified.Local17.Cover11

def width (b : ℝ) (n : ℕ) := Real.sqrt (b ^ n)
def pieces (b : ℝ) (n : ℕ) := ⌈2 / width b n⌉₊
def number (b : ℝ) (n : ℕ) := pieces b n + 1
def center (b : ℝ) (n : ℕ) (i : Fin (number b n)) : ℝ :=
  -1 + 2 * (i.val : ℝ) / pieces b n
def window (b : ℝ) (n : ℕ) (i : Fin (number b n)) :=
  Ioo (center b n i - width b n) (center b n i + width b n)

variable {b : ℝ}

lemma width_pos (hb : 0 < b) (n : ℕ) : 0 < width b n :=
  Real.sqrt_pos.mpr (pow_pos hb _)

lemma width_pow (hb : 0 < b) (n : ℕ) : width b n = (b ^ (1/2 : ℝ)) ^ n := by
  unfold width
  rw [← Real.sqrt_eq_rpow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hb.le n),ih,pow_succ]

lemma mesh_size (hb : 0 < b) (n : ℕ) :
    0 < (pieces b n : ℝ) ∧ 2 ≤ width b n * (pieces b n : ℝ) := by
  have hp := width_pos hb n
  have hl : 2 / width b n ≤ (pieces b n : ℝ) := Nat.le_ceil _
  exact ⟨(div_pos (by norm_num) hp).trans_le hl,(div_le_iff₀' hp).mp hl⟩

theorem center_mem (hb : 0 < b) (n : ℕ) (i : Fin (number b n)) :
    center b n i ∈ Icc (-1:ℝ) 1 := by
  have hp := (mesh_size hb n).1
  have hi : (i.val : ℝ) ≤ pieces b n := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have hu : 2 * (i.val : ℝ) / pieces b n ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨le_add_of_nonneg_right (by positivity),by unfold center; linarith⟩

/-- The floor index gives a strict right bound even if the mesh equals the radius. -/
theorem interval_cover (hb : 0 < b) (n : ℕ) :
    Icc (-1:ℝ) 1 ⊆ ⋃ i, window b n i := by
  rintro x ⟨hx,hy⟩
  obtain ⟨hp,hs⟩ := mesh_size hb n
  let u := (x+1) * (pieces b n : ℝ) / 2
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hp.le) (by norm_num)
  have hv : u ≤ (pieces b n : ℝ) := by unfold u; nlinarith
  let i : Fin (number b n) := ⟨⌊u⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hv)⟩
  have hl : (i.val : ℝ) ≤ u := Nat.floor_le hu
  have hr : u < (i.val : ℝ) + 1 := Nat.lt_floor_add_one u
  unfold u at hl hr
  have hlo : 2 * (i.val : ℝ) / pieces b n ≤ x + 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hhi : x + 1 - width b n < 2 * (i.val : ℝ) / pieces b n :=
    (lt_div_iff₀ hp).mpr (by linarith)
  refine mem_iUnion.mpr ⟨i,?_⟩
  unfold window center
  rw [mem_Ioo]
  constructor <;> linarith [width_pos hb n]

theorem num (hb : b ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (number b n : ℝ) ≤ 4 * (b ^ (1/2 : ℝ))⁻¹ ^ n := by
  have hp := width_pos hb.1 n
  have hw : width b n ≤ 1 := Real.sqrt_le_one.mpr (pow_le_one₀ hb.1.le hb.2.le)
  have hc : (pieces b n : ℝ) < 2 / width b n + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by norm_num) hp.le)
  rw [number,Nat.cast_add,Nat.cast_one,inv_pow,← width_pow hb.1,← div_eq_mul_inv]
  refine (add_le_add_left hc.le 1).trans ?_
  field_simp
  linarith

def hit {Ω : Type*} (S : Ω → Set ℝ) (B : Set ℝ) : Set Ω :=
  {ω | (S ω ∩ B).Nonempty}

theorem cover {Ω : Type*} (hb : 0 < b) (S : Ω → Set ℝ) (n : ℕ) :
    hit S (Icc (-1) 1) ⊆ ⋃ i, hit S (window b n i) := by
  rintro ω ⟨x,hx,hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (interval_cover hb n hy)
  exact mem_iUnion.mpr ⟨i,x,hx,hi⟩

end Unified.Local17.Cover11

#check Unified.Local17.Cover11.width
#print axioms Unified.Local17.Cover11.width
#check Unified.Local17.Cover11.pieces
#print axioms Unified.Local17.Cover11.pieces
#check Unified.Local17.Cover11.number
#print axioms Unified.Local17.Cover11.number
#check Unified.Local17.Cover11.center
#print axioms Unified.Local17.Cover11.center
#check Unified.Local17.Cover11.window
#print axioms Unified.Local17.Cover11.window
#check Unified.Local17.Cover11.width_pos
#print axioms Unified.Local17.Cover11.width_pos
#check Unified.Local17.Cover11.width_pow
#print axioms Unified.Local17.Cover11.width_pow
#check Unified.Local17.Cover11.mesh_size
#print axioms Unified.Local17.Cover11.mesh_size
#check Unified.Local17.Cover11.center_mem
#print axioms Unified.Local17.Cover11.center_mem
#check Unified.Local17.Cover11.interval_cover
#print axioms Unified.Local17.Cover11.interval_cover
#check Unified.Local17.Cover11.num
#print axioms Unified.Local17.Cover11.num
#check Unified.Local17.Cover11.hit
#print axioms Unified.Local17.Cover11.hit
#check Unified.Local17.Cover11.cover
#print axioms Unified.Local17.Cover11.cover

import Unified.HeatStart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Open windows in spectral-proof, with both endpoints of the target retained. -/
noncomputable section
open MeasureTheory Set SheTheorem

namespace Unified.Theory11.SpectralCover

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

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.width
#print axioms Unified.Theory11.SpectralCover.width
#check Unified.Theory11.SpectralCover.pieces
#print axioms Unified.Theory11.SpectralCover.pieces
#check Unified.Theory11.SpectralCover.number
#print axioms Unified.Theory11.SpectralCover.number
#check Unified.Theory11.SpectralCover.center
#print axioms Unified.Theory11.SpectralCover.center
#check Unified.Theory11.SpectralCover.window
#print axioms Unified.Theory11.SpectralCover.window
#check Unified.Theory11.SpectralCover.width_pos
#print axioms Unified.Theory11.SpectralCover.width_pos
#check Unified.Theory11.SpectralCover.width_pow
#print axioms Unified.Theory11.SpectralCover.width_pow
#check Unified.Theory11.SpectralCover.mesh_size
#print axioms Unified.Theory11.SpectralCover.mesh_size
#check Unified.Theory11.SpectralCover.center_mem
#print axioms Unified.Theory11.SpectralCover.center_mem
#check Unified.Theory11.SpectralCover.interval_cover
#print axioms Unified.Theory11.SpectralCover.interval_cover
#check Unified.Theory11.SpectralCover.num
#print axioms Unified.Theory11.SpectralCover.num
#check Unified.Theory11.SpectralCover.hit
#print axioms Unified.Theory11.SpectralCover.hit
#check Unified.Theory11.SpectralCover.cover
#print axioms Unified.Theory11.SpectralCover.cover

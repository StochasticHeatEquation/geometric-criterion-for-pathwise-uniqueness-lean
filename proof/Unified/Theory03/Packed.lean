import Unified.Theory03.Heat

namespace Unified.Theory03.Fixed

/-- The two packed fields and scale of Arithmetic.Scale.Row, with the
catalogue choice from its paired Selection.Spec. -/
structure Payload where
  choice : ℕ
  exponent : ℕ
  coefficients : ℕ
  lowers : ℕ

def readSigned (bits data col : Nat) : Int :=
  Int.ofNat ((data >>> (bits * col)) % (2^bits)) - Int.ofNat (2^(bits-1))

def Payload.word (p : Payload) (j : ℕ) := readSigned 96 p.coefficients j
def Payload.raw (p : Payload) (j : ℕ) := readSigned 320 p.lowers j

def floorAt (p : Payload) (j : ℕ) : Prop :=
  let a := p.word j
  let L := p.raw j
  a * 2^224 ≤ L * 2^p.exponent ∧ L * 2^p.exponent < (a+1) * 2^224

instance (p : Payload) (j : ℕ) : Decidable (floorAt p j) := by
  unfold floorAt
  infer_instance

instance (k : ℕ) : Decidable (selected k) := by unfold selected; infer_instance

def checked (p : Payload) : Bool :=
  decide (selected p.choice) && (List.range 19).all fun j =>
    p.raw j == cached p.choice j && decide (floorAt p j)

noncomputable section

def width (k j : ℕ) : ℝ :=
  (((slotValue k j).hi:ℝ) - (slotValue k j).lo)/S

def Payload.decoded (p : Payload) (j : ℕ) : ℝ := (p.word j:ℝ) / 2^p.exponent

theorem second_floor (p : Payload) (j : ℕ) (h : floorAt p j) :
    0 ≤ (p.raw j:ℝ)/S - p.decoded j ∧
    (p.raw j:ℝ)/S - p.decoded j < 1/2^p.exponent := by
  have hp : (0:ℝ) < 2^p.exponent := by positivity
  unfold Payload.decoded
  rw [sub_nonneg, div_le_div_iff₀ hp scale_pos, sub_lt_iff_lt_add,
    ← add_div, add_comm (1:ℝ), div_lt_div_iff₀ scale_pos hp]
  unfold S
  unfold floorAt at h
  exact_mod_cast h

theorem checked_error (p : Payload) (h : checked p = true) (j : ℕ) (hj : j < 19) :
    selected p.choice ∧ p.raw j = lower p.choice j ∧
    0 ≤ coefficient p.choice j - p.decoded j ∧
    coefficient p.choice j - p.decoded j < width p.choice j + 1/2^p.exponent := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq,cached_eq] at h
  obtain ⟨e,t⟩ := h.2 j hj
  have a := second_floor p j t
  rw [e] at a
  obtain ⟨b,c⟩ := directed_error p.choice j h.1
  refine ⟨h.1,e,?_,?_⟩
  · linarith only [b,a.1]
  · unfold width
    linarith only [c,a.2]

#print axioms second_floor
#print axioms checked_error
end
end Unified.Theory03.Fixed

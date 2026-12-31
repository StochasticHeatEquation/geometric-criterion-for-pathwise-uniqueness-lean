import RectangleGrid
open Real Finset
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {h : ℝ}

def nt (h : ℝ) := ⌊1/(8*h)⌋₊+1
def nx (h : ℝ) := ⌊1/√h⌋₊+1
def grid (h : ℝ) := range (nt h) ×ˢ range (nx h)
abbrev Label (h : ℝ) := ↥(grid h)
def t (i : Label h) := time h i.val
def x (i : Label h) := space h i.val

theorem size {u : ℝ} (hu : 0 < u) :
    1 ≤ (⌊1/u⌋₊+1:ℝ)*u ∧ (⌊1/u⌋₊+1:ℝ)*u ≤ 1+u := by
  have a := Nat.lt_floor_add_one (1/u)
  have b := Nat.floor_le (by positivity : 0 ≤ 1/u)
  constructor
  · exact ((div_lt_iff₀ hu).mp a).le
  · linarith [(le_div_iff₀ hu).mp b]

theorem sizes (hh : 0 < h) (hu : h ≤ 1) :
    (nt h:ℝ)*(h/2) ≤ 4 ∧ (nx h:ℝ)*√h ≤ 4 ∧
      1/8 ≤ ((grid h).card:ℝ) * h^((3:ℝ)/2) := by
  have a := size (show 0 < 8*h by positivity)
  have b := size (sqrt_pos.mpr hh)
  have c : √h ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [grid,card_product,card_range,card_range,nt,nx,Nat.cast_mul,Nat.cast_add,Nat.cast_add,
     Nat.cast_one, show h^((3:ℝ)/2) = h * √h by
       rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hh, Real.rpow_one]]
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith [mul_le_mul a.1 b.1 zero_le_one (zero_le_one.trans a.1)]

theorem coordinates (hh : 0 < h) (i : Label h) :
    5/4 ≤ (t i:ℝ) ∧ (t i:ℝ) ≤ 3/2 ∧ -1 ≤ x i ∧ x i ≤ 1 := by
  have hij := i.property
  simp only [grid,nt,nx,mem_product,mem_range,Nat.lt_succ_iff] at hij
  have a := (Nat.le_floor_iff (by positivity : 0 ≤ 1/(8*h))).mp hij.1
  have b := (Nat.le_floor_iff (by positivity : 0 ≤ 1/√h)).mp hij.2
  unfold t x space
  rw [valT hh]
  have a' := (le_div_iff₀ (by positivity)).mp a
  have b' := (le_div_iff₀ (by positivity)).mp b
  exact ⟨by linarith [show 0 ≤ h * i.val.1 by positivity],by linarith,
    by linarith [show 0 ≤ √h * i.val.2 by positivity],by linarith⟩

theorem inside (hh : 0 < h) (q : ℕ × ℕ) :
    q ∈ grid h ↔ (time h q:ℝ) ≤ 3/2 ∧ space h q ≤ 1 := by
  simp only [grid,nt,nx,mem_product,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (by positivity : 0 ≤ 1/(8*h)), Nat.le_floor_iff (by positivity : 0 ≤ 1/√h),
    le_div_iff₀ (by positivity : 0 < 8*h),le_div_iff₀ (by positivity : 0 < √h),
    valT hh,space]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
#print axioms sizes
#print axioms coordinates
#print axioms inside
end RectangleScreen

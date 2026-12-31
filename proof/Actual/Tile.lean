import Actual.Motion
import Actual.Ball
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit

open Metric

abbrev Node := ℤ × ℤ

def edge (m : ℕ) (i : ℤ) : ℝ := (i:ℝ) / ((m:ℝ)+1)

def step (m : ℕ) := 1/((m:ℝ)+1)

def rad (m : ℕ) := step m / 2

def origin (m : ℕ) (c : Node) : Plane :=
  (edge m c.1 - rad m,edge m c.2 + rad m)

def tile (m : ℕ) (c : Node) : Set Plane :=
  Ioc (edge m c.1) (edge m (c.1+1)) ×ˢ Ioc (edge m c.2) (edge m (c.2+1))

def strip (T : ℝ≥0) : Set Plane := Ioc 0 (T:ℝ) ×ˢ univ

def span (K : ℕ) : Set ℝ := Ioc (-((K:ℝ)+1)) ((K:ℝ)+1)

def grid (N K m : ℕ) : Finset Node :=
  (Finset.Ico 2 ((N:ℤ)*(m+1))) ×ˢ (Finset.Ico (-((K:ℤ)+1)*(m+1)) (((K:ℤ)+1)*(m+1)))

def home (m : ℕ) (z : Plane) : Node :=
  (⌈z.1*((m:ℝ)+1)⌉ - 1,⌈z.2*((m:ℝ)+1)⌉ - 1)

theorem on_strip (T : ℝ≥0) : Clock.spaceTime T = (volume : Measure Plane).restrict (strip T) := by
  rw [Clock.spaceTime,strip,Measure.volume_eq_prod]
  exact (by simpa using (Measure.prod_restrict (μ:=volume) (ν:=volume)
    (Ioc 0 (T:ℝ)) (univ : Set ℝ)))

theorem rad_lim : Tendsto rad atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun m => ?_)⟩
  · unfold rad step
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2
  · change 0 < rad m
    unfold rad step
    positivity

theorem edge_next (m : ℕ) (i : ℤ) : edge m (i+1) = edge m i + step m := by
  simp [edge,step,add_div]

theorem edge_mono (m : ℕ) : StrictMono (edge m) :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem tile_meas (m : ℕ) (c : Node) : MeasurableSet (tile m c) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem tile_iff (m : ℕ) (c : Node) (z : Plane) : z ∈ tile m c ↔ c = home m z := by
  have h (i : ℤ) (x : ℝ) :
      x ∈ Ioc (edge m i) (edge m (i+1)) ↔ i = ⌈x*((m:ℝ)+1)⌉ - 1 := by
    have h0 : 0 < (m:ℝ)+1 := by positivity
    rw [mem_Ioc,edge,edge,div_lt_iff₀ h0,le_div_iff₀ h0,← Int.lt_ceil,← Int.ceil_le]
    omega
  rw [tile,mem_prod,h,h,home,Prod.ext_iff]

theorem fits {N K m : ℕ} {c : Node} (h : c ∈ grid N K m) :
    2 ≤ c.1 ∧ edge m (c.1+1) ≤ N ∧ -((K:ℝ)+1) ≤ edge m c.2 ∧ edge m (c.2+1) ≤ (K:ℝ)+1 := by
  simp only [grid,Finset.mem_product,Finset.mem_Ico] at h
  have ht : c.1+1 ≤ (N:ℤ)*(m+1) := by omega
  have hs : c.2+1 ≤ ((K:ℤ)+1)*(m+1) := by omega
  have h0 : 0 < (m:ℝ)+1 := by positivity
  simp only [edge,div_le_iff₀ h0,le_div_iff₀ h0]
  exact ⟨h.1.1,by exact_mod_cast ht,by exact_mod_cast h.2.1,by exact_mod_cast hs⟩

theorem home_fits {N K m : ℕ} {z : Plane} (ht : z.1 ≤ (N:ℝ)) (hs : z.2 ∈ span K)
    (h : 2 * step m < z.1) : home m z ∈ grid N K m := by
  have h0 : 0 < (m:ℝ)+1 := by positivity
  have ht' : ⌈z.1*((m:ℝ)+1)⌉ ≤ (N:ℤ)*(m+1) := by
    rw [Int.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right ht h0.le
  have ht0 : (2:ℤ) < ⌈z.1*((m:ℝ)+1)⌉ := by
    rw [Int.lt_ceil]
    rw [step,← mul_div_assoc,mul_one,div_lt_iff₀ h0] at h
    exact_mod_cast h
  have hs' : ⌈z.2*((m:ℝ)+1)⌉ ≤ ((K:ℤ)+1)*(m+1) := by
    rw [Int.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right hs.2 h0.le
  have hs0 : -((K:ℤ)+1)*(m+1) < ⌈z.2*((m:ℝ)+1)⌉ := by
    rw [Int.lt_ceil]
    push_cast
    exact mul_lt_mul_of_pos_right hs.1 h0
  simp only [home,grid,Finset.mem_product,Finset.mem_Ico]
  omega

theorem near (m : ℕ) (z : Plane) :
    z ∈ closedBall (origin m (home m z)) (3 * rad m) := by
  have h := (tile_iff m (home m z) z).mpr rfl
  have h0 : 0 ≤ step m := by unfold step; positivity
  simp only [tile,mem_prod,mem_Ioc,edge_next] at h
  simp only [mem_closedBall,Prod.dist_eq,origin,Real.dist_eq,max_le_iff,abs_le,rad]
  constructor <;> constructor <;> linarith

theorem earlier {m : ℕ} {c : Node} (hc : 2 ≤ c.1) :
    closedBall (origin m c) (rad m) ⊆ Ioc 0 (edge m c.1) ×ˢ (univ : Set ℝ) := by
  have he : 2 * step m ≤ edge m c.1 := by
    have hu := (edge_mono m).monotone hc
    rw [step,← mul_div_assoc,mul_one]
    simpa [edge] using hu
  have h0 : 0 < step m := by unfold step; positivity
  intro z hz
  simp only [mem_closedBall,Prod.dist_eq,origin,Real.dist_eq,max_le_iff,abs_le,rad] at hz
  exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩
end SHEClosed.Actual.Limit

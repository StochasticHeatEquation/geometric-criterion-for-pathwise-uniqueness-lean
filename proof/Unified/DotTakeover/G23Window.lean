import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace G23.Window
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 800000

/-- Real formula used by SheTheorem.heatKernel, including the zero-lag branch. -/
def heatKernel (t x : ℝ) : ℝ :=
  if 0 < t then (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) else 0

def evolve (μ : Measure ℝ) (t x : ℝ) : ℝ := ∫ y, heatKernel t (x-y) ∂μ

theorem slice_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x-y)) μ := by
  refine (integrable_const ((Real.sqrt (2*Real.pi*t))⁻¹)).mono' ?_ ?_
  · simp only [heatKernel,if_pos ht]
    fun_prop
  · filter_upwards with y
    simp only [heatKernel,if_pos ht]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

/-- The exponential correction on one heat length is at most exp(1/2). -/
theorem gaussian_mix {H x y t : ℝ} (hH : 0 < H)
    (hxy : (y-x)^2 ≤ H) (ht : 0 ≤ t) (hu : t ≤ 1) (z : ℝ) :
    heatKernel H ((1-t)*x+t*y-z) ≤
      2*((1-t)*heatKernel H (x-z)+t*heatKernel H (y-z)) := by
  let a := -((x-z)^2)/(2*H)
  let b := -((y-z)^2)/(2*H)
  let L := (Real.sqrt (2*Real.pi*H))⁻¹
  have nn : 0 ≤ L := by unfold L; positivity
  have h : t*(1-t) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hu) hu).trans (by linarith)
  have le : -(((1-t)*x+t*y-z)^2)/(2*H) ≤ (1-t)*a+t*b+1/2 := by
    have bnd := (mul_le_mul_of_nonneg_right h (sq_nonneg (y-x))).trans
      (by simpa using hxy : 1*(y-x)^2 ≤ H)
    unfold a b
    field_simp
    nlinarith only [bnd]
  have conv : Real.exp ((1-t)*a+t*b) ≤ (1-t)*Real.exp a+t*Real.exp b := by
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ a) (mem_univ b)
      (sub_nonneg.mpr hu) ht (by ring : 1-t+t = 1)
  have half : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  simp only [heatKernel,if_pos hH]
  calc
    _ ≤ L * Real.exp ((1-t)*a+t*b+1/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) nn
    _ = L * (Real.exp ((1-t)*a+t*b)*Real.exp (1/2)) := by rw [Real.exp_add]
    _ ≤ L * (((1-t)*Real.exp a+t*Real.exp b)*2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul conv half (Real.exp_pos _).le
        ((Real.exp_pos _).le.trans conv)) nn
    _ = _ := by unfold L a b; ring

theorem between (μ : Measure ℝ) [IsFiniteMeasure μ] {H B x y z : ℝ} (hH : 0 < H)
    (hx : evolve μ H x ≤ B) (hy : evolve μ H y ≤ B)
    (d : y-x ≤ Real.sqrt H) (xz : x ≤ z) (zy : z ≤ y) :
    evolve μ H z ≤ 2*B := by
  obtain ⟨a,t,ha,ht,eq,e⟩ := (Convex.mem_Icc (xz.trans zy)).mp (show z ∈ Icc x y from ⟨xz,zy⟩)
  have hu : t ≤ 1 := by linarith
  rw [show a = 1-t by linarith] at e
  have sq : (y-x)^2 ≤ H := by
    have step := pow_le_pow_left₀ (sub_nonneg.mpr (xz.trans zy)) d 2
    rwa [Real.sq_sqrt hH.le] at step
  rw [← e]
  unfold evolve
  refine le_trans (b := ∫ w, 2*((1-t)*heatKernel H (x-w)+t*heatKernel H (y-w))
      ∂μ) ?_ ?_
  · apply integral_mono (slice_integrable μ hH _)
      ((((slice_integrable μ hH x).const_mul (1-t)).add
        ((slice_integrable μ hH y).const_mul t)).const_mul 2)
    exact fun w => gaussian_mix hH sq ht hu w
  · rw [integral_const_mul,integral_add ((slice_integrable μ hH x).const_mul (1-t))
      ((slice_integrable μ hH y).const_mul t),integral_const_mul,integral_const_mul]
    change 2*((1-t)*evolve μ H x+t*evolve μ H y) ≤ 2*B
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hy ht]

theorem thin_length {S : Set ℝ} {L δ : ℝ} (hL : 0 < L) (upper : L ≤ 1)
    (hδ : 0 ≤ δ) (inside : S ⊆ Icc (-2) 2)
    (thin : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ≤ L → y-x ≤ δ) :
    volume S ≤ ENNReal.ofReal (10*δ/L) := by
  let N := ⌊4/L⌋₊ + 1
  let cell := fun n : ℕ => S ∩ Icc ((n:ℝ)*L-2) (((n:ℝ)+1)*L-2)
  have cov : S ⊆ ⋃ n ∈ Finset.range N, cell n := by
    intro x hx
    obtain ⟨left,right⟩ := inside hx
    let n := ⌊(x+2)/L⌋₊
    have hn : n ≤ ⌊4/L⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
    have h1 : (n:ℝ)*L ≤ x+2 :=
      (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (by linarith) hL.le))
    have h2 : x+2 < ((n:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
    exact mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hx,
      by linarith,by linarith⟩
  have size (n : ℕ) : volume (cell n) ≤ ENNReal.ofReal (2*δ) := by
    rcases (cell n).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · simp [empty]
    have inc : cell n ⊆ Icc (x-δ) (x+δ) := by
      intro y hy
      obtain ⟨sx,ax,bx⟩ := hx
      obtain ⟨sy,ay,by'⟩ := hy
      rcases le_total x y with h|h
      · have small := thin x sx y sy h (by linarith)
        exact ⟨by linarith,by linarith⟩
      · have small := thin y sy x sx h (by linarith)
        exact ⟨by linarith,by linarith⟩
    refine (measure_mono inc).trans ?_
    rw [Real.volume_Icc,show x+δ-(x-δ) = 2*δ by ring]
  have len : (N:ℝ)*L ≤ 5 := by
    have h := (le_div_iff₀ hL).mp (Nat.floor_le (show (0:ℝ) ≤ 4/L by positivity))
    unfold N
    push_cast
    linarith
  calc
    volume S ≤ ∑ i ∈ Finset.range N, volume (cell i) :=
      (measure_mono cov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (2*δ) := Finset.sum_le_sum fun i _ => size i
    _ = ENNReal.ofReal ((N:ℝ)*(2*δ)) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hL).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right len hδ]))

def exceptional (μ : Measure ℝ) (H R B : ℝ) : Set ℝ :=
  {x | x ∈ Icc (-2) 2 ∧ evolve μ H x ≤ B ∧
    (2*B < evolve μ H (x-Real.sqrt H/R) ∨ 2*B < evolve μ H (x+Real.sqrt H/R))}

/-- Holds even for the zero measure. -/
theorem neighbor_window_exception (μ : Measure ℝ) [IsFiniteMeasure μ] {H R B : ℝ}
    (hH : 0 < H) (up : H ≤ 1) (hR : 1 ≤ R) :
    volume (exceptional μ H R B) ≤ ENNReal.ofReal (20/R) := by
  let δ := Real.sqrt H/R
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hl := Real.sqrt_pos.mpr hH
  have hd : 0 ≤ δ := (div_pos hl hr).le
  let S := fun (f : ℝ → ℝ) =>
    {x | x ∈ Icc (-2) 2 ∧ evolve μ H x ≤ B ∧ 2*B < evolve μ H (f x)}
  have left : volume (S (fun x => x-δ)) ≤ ENNReal.ofReal (10*δ/Real.sqrt H) := by
    refine thin_length hl (Real.sqrt_le_one.mpr up) hd (fun x hx => hx.1) ?_
    intro x hx y hy xy d
    by_contra! big
    exact (not_lt_of_ge (between μ hH hx.2.1 hy.2.1 d (by linarith : x ≤ y-δ)
      (by linarith))) hy.2.2
  have right : volume (S (fun x => x+δ)) ≤ ENNReal.ofReal (10*δ/Real.sqrt H) := by
    refine thin_length hl (Real.sqrt_le_one.mpr up) hd (fun x hx => hx.1) ?_
    intro x hx y hy xy d
    by_contra! big
    exact (not_lt_of_ge (between μ hH hx.2.1 hy.2.1 d (by linarith : x ≤ x+δ)
      (by linarith))) hx.2.2
  have sub : exceptional μ H R B ⊆ S (fun x => x-δ) ∪ S (fun x => x+δ) := by
    rintro x ⟨h,hb,hm|hp⟩
    · exact .inl ⟨h,hb,hm⟩
    · exact .inr ⟨h,hb,hp⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add left right).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by unfold δ; field_simp <;> ring)

#print axioms gaussian_mix
#print axioms between
#print axioms thin_length
#print axioms neighbor_window_exception
end G23.Window

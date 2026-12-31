import Unified.Theory12.ShiftDrift

noncomputable section
open MeasureTheory Filter Topology Set Unified.Theory12
open scoped NNReal ENNReal
namespace SHEUnified.R4

/-- A cofinal sequence of widths 2^(-k) in the existing path criterion. -/
def bandIndex (k : ℕ) : ℕ := 2^k - 1

theorem band_width (k : ℕ) : width (bandIndex k) = ((2:ℝ)^k)⁻¹ := by
  have h : bandIndex k + 1 = 2^k := by
    have hp : k < 2^k := Nat.lt_two_pow_self
    unfold bandIndex
    omega
  unfold width
  rw [← Nat.cast_add_one,h,Nat.cast_pow,Nat.cast_ofNat,one_div]

/-- The normalized difference of the two diffusion coefficients, used
only while the lower minus upper coordinate lies in the indicated band. -/
def bandWeight (k : ℕ) (d f : ℝ) : ℝ :=
  if d ∈ Icc 0 (width (bandIndex k)) then (2:ℝ)^k * f else 0

theorem weight_bound {d f C : ℝ} (hc : 0 ≤ C) (hf : |f| ≤ C * |d|) (k : ℕ) :
    |bandWeight k d f| ≤ C := by
  unfold bandWeight
  split
  · rename_i hd
    have hs : (2:ℝ)^k * d ≤ 1 := by
      have h := hd.2
      rw [band_width,← one_div] at h
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp h
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
    rw [abs_of_nonneg hd.1] at hf
    calc
      _ ≤ (2:ℝ)^k * (C * d) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = C * ((2:ℝ)^k * d) := by ring
      _ ≤ C := mul_le_of_le_one_right hc hs
  · simpa using hc

/-- The total squared weight over any finite collection of initial
dyadic scales has a deterministic bound independent of both states. -/
theorem weight_budget {d f C : ℝ} (hc : 0 ≤ C) (hf : |f| ≤ C * |d|) (K : ℕ) :
    ∑ k ∈ Finset.range K, bandWeight k d f ^ 2 ≤ 2 * C ^ 2 := by
  have geom (n : ℕ) :
      ∑ k ∈ Finset.range n, bandWeight k d f ^ 2 ≤ ((2:ℝ)^n * f)^2 / 2 := by
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ (2:ℝ) n]
      have hn : bandWeight n d f ^ 2 ≤ ((2:ℝ)^n * f)^2 := by
        unfold bandWeight
        split
        · exact le_rfl
        · simpa using sq_nonneg ((2:ℝ)^n * f)
      nlinarith only [ih,hn,sq_nonneg ((2:ℝ)^n * f)]
  induction K with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hd : d ∈ Icc 0 (width (bandIndex n))
    · have hb := pow_le_pow_left₀ (abs_nonneg _) (weight_bound hc hf n) 2
      rw [sq_abs,bandWeight,if_pos hd] at hb
      rw [bandWeight,if_pos hd]
      linarith only [geom n,hb,sq_nonneg C]
    · simpa only [bandWeight,if_neg hd,zero_pow (by decide : 2 ≠ 0),add_zero] using ih

/-- The deterministic step is valid for a finite subset of the integer
line. The neighbors outside the subset have value zero. -/
theorem grid_path_order {S : Finset ℤ} {T : ℝ≥0} {l : ℝ}
    {U V M N : ℝ≥0 → S → ℝ} {h : S → ℝ≥0 → ℝ} {e : S → ℝ} {b : ℝ → ℝ}
    (hl : 0 < l) (he : ∀ i, 0 ≤ e i) (hb : ∀ x, 0 ≤ b x) (hc : Continuous b)
    (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i)) (hd : ∀ i, ∃ C, ∀ t, h i t ≤ C)
    (hu : ∀ i, Continuous (fun t => U t i)) (hv : ∀ i, Continuous (fun t => V t i))
    (eu : HeatPath l T (U 0) U M 0)
    (ev : HeatPath l T (V 0) V N (pushPath h e b V))
    (hz : ∀ i, U 0 i ≤ V 0 i)
    (hq : ∀ i, ∀ᶠ k : ℕ in atTop, quietBand T (fun t => U t i - V t i)
      (fun t => M t i) (fun t => N t i) (bandIndex k)) :
    ∀ t ≤ T, ∀ i, U t i ≤ V t i := by
  have bound := heat_step hl hu hv eu ev (push_mono hh hm hd he hb hc hv)
  have quiet : ∃ᶠ k : ℕ in atTop, ∀ i, quietBand T (fun t => U t i - V t i)
      (fun t => M t i) (fun t => N t i) k := by
    apply frequently_atTop.mpr
    intro j
    obtain ⟨k,hk,hqk⟩ := ((eventually_ge_atTop j).and (eventually_all.mpr hq)).exists
    have hp : k < 2^k := Nat.lt_two_pow_self
    exact ⟨bandIndex k,by unfold bandIndex; omega,hqk⟩
  have hpath := path_order hl (fun i => (hu i).sub (hv i)) bound quiet
    (fun i => sub_nonpos.mpr (hz i))
  exact fun t ht i => sub_nonpos.mp (hpath t ht i)

end SHEUnified.R4

import Unified.Laplace30.Lattice
import Unified.Laplace30.Quantitative

/- No convexity of the capped coefficient is used. Both truncation
   errors are one-sided relative to the same original rate. -/
noncomputable section
open MeasureTheory Real Filter Set
open Unified.Laplace30
open scoped NNReal ENNReal Topology
namespace Unified.Hit27.Reaction

variable {ξ α γ b a r : ℝ} {κ : Measure ℝ}

structure Matches (ξ α γ b : ℝ) (F : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ r → 0 ≤ F r
  le : ∀ r, 0 ≤ r → F r ≤ Laplace30.rate ξ α γ r
  eq : ∀ r, 0 ≤ r → r ≤ b → F r = Laplace30.rate ξ α γ r

theorem clipped_input (hξ : 0 < ξ) (ha : 0 < α) (hg : 0 < γ) (hb : 0 < b) :
    Matches ξ α γ b (fun r => Laplace30.rate ξ α γ (min r b)) := by
  constructor
  · intro r hr
    exact Real.rpow_nonneg (gap_nn hξ hg (le_min hr hb.le)) _
  · intro r hr
    refine Real.rpow_le_rpow (gap_nn hξ hg (le_min hr hb.le)) ?_ ha.le
    exact sub_le_sub (Real.rpow_le_rpow (add_nonneg (le_min hr hb.le) hξ.le)
      (add_le_add (min_le_left r b) le_rfl) hg.le) le_rfl
  · intro r _ h
    rw [min_eq_left h]

theorem clipped_amplitude (hξ : 0 < ξ) (ha : 0 < α) (hg : 0 < γ) (hu : γ < 1)
    (hb : 0 < b) (hab : b^γ ≤ a) :
    Matches ξ α γ b (fun r => (min (Laplace30.gap ξ γ r) a)^α) := by
  have ha0 := (Real.rpow_pos_of_pos hb γ).le.trans hab
  constructor
  · intro r hr
    exact Real.rpow_nonneg (le_min (gap_nn hξ hg hr) ha0) _
  · intro r hr
    exact Real.rpow_le_rpow (le_min (gap_nn hξ hg hr) ha0) (min_le_left _ _) ha.le
  · intro r hr h
    have hgap : Laplace30.gap ξ γ r ≤ r^γ :=
      sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hr hξ.le hg.le hu.le)
    change (min (Laplace30.gap ξ γ r) a)^α = (Laplace30.gap ξ γ r)^α
    rw [min_eq_left (hgap.trans ((Real.rpow_le_rpow hr h hg.le).trans hab))]

theorem cap_bound {F : ℝ → ℝ} (h : Matches ξ α γ b F)
    (hξ : 0 < ξ) (ha : 0 < α) (hg : 0 < γ) (hu : γ < 1)
    (hb : 0 < b) (hr : 0 ≤ r) :
    0 ≤ Laplace30.rate ξ α γ r - F r ∧
    Laplace30.rate ξ α γ r - F r ≤ b^(-(α-γ*α)) * r^α := by
  refine ⟨sub_nonneg.mpr (h.le _ hr),?_⟩
  rcases le_total r b with he | he
  · rw [h.eq r hr he,sub_self]
    exact mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hr _)
  · have hr' := hb.trans_le he
    have he' : 0 < α-γ*α := by nlinarith
    calc
      _ ≤ Laplace30.rate ξ α γ r := sub_le_self _ (h.nonneg _ hr)
      _ ≤ r^(γ*α) := rate_upper hξ ha hg hu hr
      _ = r^(-(α-γ*α)) * r^α := by
        rw [← Real.rpow_add hr',show -(α-γ*α)+α=γ*α by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hb he (neg_nonpos.mpr he'.le))
        (Real.rpow_nonneg hr _)

/-- The absolute error is controlled by the larger of the two errors,
    so no factor two is required. -/
theorem uniform_signed (hk : Represents κ ξ α γ)
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 0 < γ) (hu : γ < 1)
    {B : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (hp : ∀ n, 0 < B n)
    (ht : Tendsto B atTop atTop) (hc : ∀ n, Matches ξ α γ (B n) (F n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r → |F n r - truncated κ n r| ≤ δ * r^α := by
  have ha0 : 0 < α := by linarith
  have he : 0 < α-γ*α := by nlinarith
  have hsmall := (tendsto_rpow_neg_atTop he).comp ht
  filter_upwards [hsmall.eventually (gt_mem_nhds hδ),
    hk.uniform_remainder hξ ha ha' hg hu hδ] with n hn hcut r hr
  have hcap := cap_bound (hc n) hξ ha0 hg hu (hp n) hr
  have hprice := hcap.2.trans (mul_le_mul_of_nonneg_right
    (show (B n)^(-(α-γ*α)) ≤ δ from le_of_lt hn) (Real.rpow_nonneg hr α))
  obtain ⟨h₁,h₂⟩ := hcut r hr
  exact abs_le.mpr ⟨by linarith,by linarith [hcap.1]⟩

/-- For cutoff 1/(n+1) choose the forward input cap n+1. The same
    constant 4 as the R5 mark-cutoff estimate suffices. -/
theorem rate_signed (hk : Represents κ ξ α γ)
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 0 < γ) (hu : γ < 1)
    (n : ℕ) {F : ℝ → ℝ} (hc : Matches ξ α γ ((n:ℝ)+1) F)
    (hr : 0 ≤ r) :
    |F r - truncated κ n r| ≤ (4 * ((n:ℝ)+1)^(-(α-γ*α))) * r^α := by
  obtain ⟨h₁,h₂⟩ := hk.rate_cutoff hξ ha ha' hg hu n hr
  obtain ⟨h₃,h₄⟩ := cap_bound hc hξ (zero_lt_one.trans ha) hg hu (by positivity) hr
  have hp : 0 ≤ ((n:ℝ)+1)^(-(α-γ*α)) * r^α :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Unified.Hit27.Reaction

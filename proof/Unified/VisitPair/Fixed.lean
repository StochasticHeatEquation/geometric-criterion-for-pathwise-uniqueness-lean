import Unified.VisitPair.Rectangle
import Unified.VisitPair.Errors

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair

theorem first_rate {m δ : ℕ → ℝ} (c : ℝ)
    (h : Tendsto (fun n => δ n / m n) atTop (𝓝 0)) :
    Tendsto (fun n => firstError c (δ n) / m n) atTop (𝓝 0) := by
  simpa only [firstError, mul_div_assoc, mul_zero] using h.const_mul (Real.exp 1 * c)

theorem second_rate {m e δ : ℕ → ℝ} (K η : ℝ)
    (he : Tendsto (fun n => e n / m n) atTop (𝓝 0))
    (hd : Tendsto (fun n => δ n / m n) atTop (𝓝 0)) :
    Tendsto (fun n => secondError K η (e n) (δ n) / m n) atTop (𝓝 0) := by
  simpa only [secondError, mul_div_assoc, add_div, mul_zero, add_zero] using
    (he.add (hd.const_mul (2*Real.exp (-K)))).const_mul η

theorem loss_rate {m e q₀ q₁ : ℕ → ℝ} (c w : ℝ)
    (he : Tendsto (fun n => e n / m n) atTop (𝓝 0))
    (h₀ : Tendsto q₀ atTop (𝓝 0)) (h₁ : Tendsto q₁ atTop (𝓝 0)) :
    Tendsto (fun n => loss c w (e n) (m n) (q₀ n) (q₁ n)) atTop (𝓝 0) := by
  simpa only [loss, mul_div_assoc, mul_zero, add_zero] using
    ((h₀.const_mul c).add h₁).add (he.const_mul w)

universe u₁ u₂
variable {Ω : ℕ → Type u₁} [ms : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (ms n)} {X Y : ∀ n, Paths.Process (Ω n)}
    {D : ℕ → Type u₂} [∀ n, MeasurableSpace (D n)]
    {ρ : ∀ n, Measure (D n)} [∀ n, IsProbabilityMeasure (ρ n)]
    {N : ∀ n, ℝ → Ω n → D n} {f : ∀ n, State × D n → State}
    {m e : ℕ → ℝ} {h u k H C₂ C c : ℝ}

/-- At a fixed finite grid, m is the original sampling mass for every
restart. The future record, original space and law can all depend on n. -/
theorem biased_first_fixed
    (p : ∀ n, Pair (P n) (F n) (X n) (Y n) (m n)) (hm : ∀ n, 0 < m n)
    (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1) (hH : 0 < H)
    (hc : 0 < c) (hC : 0 < C)
    (he : ∀ n, 0 ≤ e n) (err : Tendsto (fun n => e n / m n) atTop (𝓝 0))
    (tail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (Q (P n) (X n) (Y n) (m n)).real (exceed (X n) (Y n) δ)) atTop (𝓝 0))
    (cuts : ∀ n, ∀ t ∈ times, Cut (P n) (ρ n) (X n) (Y n)
      (s₀ h t) (s₁ h u t) (N n t) (f n))
    (ordinary : ∀ᶠ n in atTop, ∀ x ∈ centers, UnitFirst (ρ n) (f n) u k x H C₂ C c (e n)) :
    0 < c/2 ∧ 0 < c ∧ 0 < C ∧
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        c * bracket (fromGrid (P n) (X n) (Y n) (m n) h u k H C₂) - r n ≤
          bracket (toGrid (P n) (X n) (Y n) (m n) h u k H C c) := by
  have hw := weight_pos hu k
  refine ⟨half_pos hc,hc,hC,fun n => gridLoss (P n) (X n) (Y n) (m n) u k c (e n),?_,?_,?_⟩
  · intro n
    exact add_nonneg (add_nonneg (mul_nonneg hc.le measureReal_nonneg) measureReal_nonneg)
      (div_nonneg (mul_nonneg hw.le (he n)) (hm n).le)
  · exact loss_rate c (weight u k) err (tail _ hw) (tail _ (mul_pos (half_pos hc) hw))
  · filter_upwards [ordinary] with n hn
    exact biased_grid (p n) (hm n) hu uh hh hH hc (he n) (cuts n) hn

end Unified.VisitPair

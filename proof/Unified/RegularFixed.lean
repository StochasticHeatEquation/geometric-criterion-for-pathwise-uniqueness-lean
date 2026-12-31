import Unified.RegularDrivers

/-! Selecting the chaining exponents for the full parameter range and
upgrading a Lebesgue-almost-every-delay trace to each prescribed delay. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open HeatStart Shift.Endpoint
variable {D T : ℝ≥0} {x z ε δ H : ℝ} {n : ℕ}


open Stable
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {b : Stable.Index} {N : MarkedPRM b P F}


theorem white_exponents (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1) :
    2 < 2/γ ∧ ∃ H : ℝ, 0 < H ∧ H < min 1 ((3-2)/2) ∧ 1 < H * (2/γ) := by
  have hγ : 0 < γ := by linarith [hg.1]
  obtain ⟨H,h1,h2⟩ := exists_between (show γ/2 < (1:ℝ)/2 by linarith [hg.2])
  refine ⟨(lt_div_iff₀ hγ).mpr (by linarith [hg.2]),H,by linarith,
    lt_min (by linarith) (by linarith),?_⟩
  rw [← mul_div_assoc,lt_div_iff₀ hγ]
  linarith

theorem stable_exponents (b : Stable.Index) (hg : 1 / b.val ≤ γ ∧ γ < 1) :
    0 < b.val*γ ∧ ∃ (q H : ℝ), 1 ≤ q ∧ b.val*γ ≤ q ∧ q < b.val ∧
      0 < H ∧ H < min 1 ((3-b.val)/b.val) ∧ 1 < H*q := by
  have ha := zero_lt_one.trans b.property.1
  have hj : 1 ≤ b.val * γ := by rw [mul_comm];exact (div_le_iff₀ ha).mp hg.1
  have hi : 1 / b.val < min 1 ((3-b.val)/b.val) :=
    lt_min ((div_lt_iff₀ ha).mpr (by linarith [b.property.1]))
      ((div_lt_div_iff_of_pos_right ha).mpr (by linarith [b.property.2]))
  obtain ⟨H,hl,hu⟩ := exists_between hi
  have hp := (one_div_pos.mpr ha).trans hl
  have hb : max (b.val*γ) (1/H) < b.val :=
    max_lt (mul_lt_of_lt_one_right ha hg.2) ((div_lt_iff₀ hp).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hl))
  obtain ⟨q,hq,hq'⟩ := exists_between hb
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hq
  exact ⟨zero_lt_one.trans_le hj, q,H,hj.trans h1.le,h1.le,hq',hp,hu,
    by rw [mul_comm]; exact (div_lt_iff₀ hp).mp h2⟩

theorem white_regular (h : WhiteEvolution W γ ξ X u) (hs : TypicalDelay P X)
    (hD : 0 < D) : ∀ᵐ ω ∂P, X D ω ∈ regularMeasures := by
  obtain ⟨hq,H,hH,hH',hβ⟩ := white_exponents h.admissible
  exact regular_at h.paths hs hD (by norm_num : (1:ℝ) < 2) le_rfl (by norm_num) hq.le
    hH hH' hβ (square_budget h) (white_values h D) (white_increments h hD hH hH')

theorem jump_regular (h : JumpEvolution N γ ξ X u) (hs : TypicalDelay P X)
    (hD : 0 < D) : ∀ᵐ ω ∂P, X D ω ∈ regularMeasures := by
  obtain ⟨hj,q,H,hq,hjq,hqa,hH,hH',hβ⟩ := stable_exponents b h.admissible
  exact regular_at h.paths hs hD b.property.1 b.property.2.le hj hjq hH hH' hβ
    h.global_clock (jump_values h D hq hqa) (jump_increments h D H hq hqa)

end Unified.Regular

namespace Unified.Shift
open Regular
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {γ : ℝ}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {b : Stable.Index} {N : Stable.MarkedPRM b P F}

theorem WhiteEvolution.fixed_of_typical (h : WhiteEvolution W γ ξ X u)
    (hs : TypicalDelay P X) : Fixed X P :=
  fun t ht => recover_ae ((h.paths.adapted t).mono (F.le _) le_rfl) (white_regular h hs ht)

theorem JumpEvolution.fixed_of_typical (h : JumpEvolution N γ ξ X u)
    (hs : TypicalDelay P X) : Fixed X P :=
  fun t ht => recover_ae ((h.paths.adapted t).mono (F.le _) le_rfl) (jump_regular h hs ht)

end Unified.Shift

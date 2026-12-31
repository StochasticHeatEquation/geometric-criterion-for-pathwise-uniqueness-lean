import Unified.RegularCosts

/-! Recovering a density at one prescribed time by localization and
spatial chaining. Only the moment assumptions on individual tests will
need separate verification for the two noises. -/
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


variable [IsProbabilityMeasure P] {α : ℝ} {C E : ℝ≥0∞}

theorem localized_increments (h : RandomPaths P F α ξ X u) (hs : TypicalDelay P X)
    (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2) (hj : 0 < j) (hjq : j ≤ q)
    (hH : 0 < H) (hH' : H < min 1 ((3-a)/a))
    (hτ : IsStoppingTime F (limitStop ξ u j n)) (hC : C < ∞) (hE : E < ∞)
    (hv : ValueBound P (limitStop ξ u j n) ξ X u D a j q C)
    (hi : IncrementBound P (limitStop ξ u j n) ξ X u D a j q H E) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (x z ε : ℝ), |x-z| ≤ 1 → ε ∈ Ioc (0:ℝ) 1 →
    (∫⁻ ω in {ω | (D : WithTop ℝ≥0) ≤ limitStop ξ u j n ω},
      ENNReal.ofReal |evolve (X D ω) ε x - evolve (X D ω) ε z| ^ q ∂P) ≤
      B * ENNReal.ofReal |x-z| ^ (H*q) := by
  obtain ⟨A,hA,hh⟩ := interior h hs hD ha.le ha2 hj hjq hτ hC hv _
    (half_pos (NNReal.coe_pos.mpr hD))
  obtain ⟨Z,hZ,hz⟩ := delta_clock h.predictable hj.le hτ hD ha hH hH' hA hh
  obtain ⟨L,hL,hl⟩ := start_difference hD (hH'.le.trans (min_le_left _ _)) n
  have hq := hj.trans_le hjq
  obtain ⟨B,hB,hb⟩ := perturb (P:=P) hq le_rfl hE hL
  refine ⟨B*(1+Z),ENNReal.mul_lt_top hB (by finiteness),fun x z ε hd he => ?_⟩
  by_cases hx : x=z
  · simp [hx,ENNReal.zero_rpow_of_pos hq]
  have hd' : |x-z| ∈ Ioc (0:ℝ) 1 := ⟨abs_pos.mpr (sub_ne_zero.mpr hx),hd⟩
  let v (ω : Ω) := evolve (X D ω) ε x - evolve (X D ω) ε z
  let w (ω : Ω) := evolve (ξ ω) ((D:ℝ)+ε) x - evolve (ξ ω) ((D:ℝ)+ε) z
  rw [rescale v hd'.1 hq hH]
  refine mul_le_mul_left (hb _ (fun ω => w ω / |x-z|^H) _ _
    (F.le _ _ (hτ.measurableSet_ge D)) ?_ ?_) _
  · intro ω hw
    exact hl x z ε hd' he _ (initial_le hD hw)
  · simp only [← sub_div]
    exact (hi x z ε hd' he).trans (mul_le_mul_right (add_le_add le_rfl
      (hz x z ε hd' he)) _)

theorem regular_at [F.IsComplete P] [F.IsRightContinuous]
    (h : RandomPaths P F α ξ X u) (hs : TypicalDelay P X)
    (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2) (hj : 0 < j) (hjq : j ≤ q)
    (hH : 0 < H) (hH' : H < min 1 ((3-a)/a)) (hβ : 1 < H*q)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u j ω p ∂spaceTime T) < ∞)
    (hv : ∀ τ, IsStoppingTime F τ → ∃ C, C < ∞ ∧ ValueBound P τ ξ X u D a j q C)
    (hi : ∀ τ, IsStoppingTime F τ → ∃ E, E < ∞ ∧ IncrementBound P τ ξ X u D a j q H E) :
    ∀ᵐ ω ∂P, X D ω ∈ regularMeasures := by
  have hr (n : ℕ) : ∀ᵐ ω ∂P, (D : WithTop ℝ≥0) ≤ limitStop ξ u j n ω →
      X D ω ∈ regularMeasures := by
    have hτ := limitStop_time h.initial_measurable h.predictable j n
    obtain ⟨C,hC,hv'⟩ := hv _ hτ
    obtain ⟨E,hE,hi'⟩ := hi _ hτ
    obtain ⟨B,hB,hb⟩ := localized_increments h hs hD ha ha2 hj hjq hH hH' hτ hC hE hv' hi'
    exact (ae_restrict_iff' (F.le _ _ (hτ.measurableSet_ge D))).mp
      (regular_of_increments ((h.adapted D).mono (F.le _) le_rfl)
        (hj.trans_le hjq) hβ hB.ne hb)
  filter_upwards [limitStop_cover h.predictable hj.le hc ξ D,ae_all_iff.mpr hr] with ω hw ht
  obtain ⟨n,hn⟩ := hw
  exact ht n hn

end Unified.Regular

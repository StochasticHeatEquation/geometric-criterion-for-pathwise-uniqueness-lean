import Unified.Local20.UniformOffBoxResidual
import Unified.Local17.WeakHeat

/-! The original rawClock and h=scale n instance. The original linear
bound supplies the mixed heat moments; no previous offInput is assumed. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical
local notation "FM" => FiniteMeasure ℝ
universe v
variable {K : Law} {α γ C : ℝ} {Ω : Type v} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {μ₁ μ₂ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem secant_uniform_off_input (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν (powerIndex α γ) 0 γ C)
    (px : Paths.PathData P F α μ₁ X u) (py : Paths.PathData P F α μ₂ Y v)
    (tx : ∀ t, Shift.Transition P F X t (K t)) (ty : ∀ t, Shift.Transition P F Y t (K t))
    {b : ℝ} (hb : 0 < b) {E : ℕ → ℝ → ℝ → Ω → ℝ}
    (past : ∀ n s x, Measurable[F (s-400*scale n).toNNReal] (E n s x))
    (clk : clockInput P F u v α γ b (powerIndex α γ) E)
    (mix : ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState X (powerIndex α γ) (scale n) s x w) ∧
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState Y (powerIndex α γ) (scale n) s x w)) :
    offInput P X (powerIndex α γ) E ∧ offInput P Y (powerIndex α γ) E := by
  let k := powerIndex α γ
  let H := b^(-1/(1-γ))
  have pH : 0 ≤ H := Real.rpow_nonneg hb.le _
  have pγ : 0 < γ := (one_div_pos.mpr (by linarith : 0 < α)).trans_le hg
  obtain ⟨A,pA,a⟩ := clk
  obtain ⟨C',pC',h⟩ := uniform_off_box_error_mixed actual ha ha' pγ.le hg' hc pH
    (Real.rpow_nonneg pH γ) heatControlPos pA bands
  have both : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ n,
      ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
        (¬ inBox L (startState X k (scale n) s x w) →
          max (E n s x w) 0 ≤ ε*startWeight X k (scale n) s x w) ∧
        (¬ inBox L (startState Y k (scale n) s x w) →
          max (E n s x w) 0 ≤ ε*startWeight Y k (scale n) s x w) := by
    intro ε pε
    obtain ⟨L,pL,bd⟩ := h ε pε
    refine ⟨L,pL,?_⟩
    intro n
    filter_upwards [mix n,a n,ae_restrict_mem measurableSet_Ioi] with s ms cs hs
    filter_upwards [ms,cs] with x mx cx
    have hh := scalePos n
    have hu : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let R := secantWindow u v γ b k (scale n) s x
    have cap := secantWindow_residual (P := P) (k := k) (s := s) (x := x) px.predictable py.predictable hh hb pγ hg'
    have mix' : ∀ᵐ w ∂P, E n s x w ≤
        heatControl*min (mixedMoment (startState X k (scale n) s x w))
          (mixedMoment (startState Y k (scale n) s x w)) := by
      filter_upwards [mx] with w mw
      rw [mul_min_of_nonneg _ _ heatControlPos.le]
      exact (le_max_left _ _).trans (le_min mw.1 mw.2)
    have clk' : ∀ᵐ w ∂P, E n s x w ≤ A * P[slabIntegral (generalIntensity α R) |
        F (s-400*scale n).toNNReal] w ^ (1/α) := by
      change ∀ᵐ w ∂P, E n s x w ≤ A * P[rawClock u v α γ b k (scale n) s x |
        F (s-400*scale n).toNNReal] w ^ (1/α)
      exact cx.mono fun w cw => (le_max_left _ _).trans cw
    have out := bd px py tx ty (scale n) s x hh hu hs R (E n s x) cap (past n s x) mix' clk'
    exact out.mono fun w hw => hw.2.2 L le_rfl
  constructor
  · intro ε pε
    obtain ⟨L,pL,e⟩ := both ε pε
    exact ⟨L,pL,fun n => (e n).mono fun _ es => es.mono fun _ ex => ex.mono fun _ hw => hw.1⟩
  · intro ε pε
    obtain ⟨L,pL,e⟩ := both ε pε
    exact ⟨L,pL,fun n => (e n).mono fun _ es => es.mono fun _ ex => ex.mono fun _ hw => hw.2⟩

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_secant_uniform_off_input {W : WhiteNoise P F}
    (sx : Gaussian.WeakSolution W γ μ₁ X u) (sy : Gaussian.WeakSolution W γ μ₂ Y v)
    (hx : μ₁ ≠ 0) (hy : μ₂ ≠ 0) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (Shift.whiteKernel.{v} sx.admissible 1 ν) ν (powerIndex 2 γ) 0 γ C)
    {b : ℝ} (hb : 0 < b) {E : ℕ → ℝ → ℝ → Ω → ℝ}
    (past : ∀ n s x, Measurable[F (s-400*scale n).toNNReal] (E n s x))
    (clk : clockInput P F u v 2 γ b (powerIndex 2 γ) E)
    (mix : ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState X (powerIndex 2 γ) (scale n) s x w) ∧
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState Y (powerIndex 2 γ) (scale n) s x w)) :
    offInput P X (powerIndex 2 γ) E ∧ offInput P Y (powerIndex 2 γ) E := by
  have px := white_weak_heat hx sx
  have py := white_weak_heat hy sy
  exact secant_uniform_off_input (white_actual_law.{v} sx.admissible) (by norm_num) le_rfl
    sx.admissible.1 sx.admissible.2 hc bands px.1 py.1 px.2.2.1 py.2.2.1 hb past clk mix

theorem jump_secant_uniform_off_input {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (sx : Stable.LocalWeakSolution D γ μ₁ X u) (sy : Stable.LocalWeakSolution D γ μ₂ Y v)
    (hx : μ₁ ≠ 0) (hy : μ₂ ≠ 0) (hc : 0 ≤ C)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (Shift.jumpKernel.{v} (b:=a) sx.admissible 1 ν) ν (powerIndex a.val γ) 0 γ C)
    {b : ℝ} (hb : 0 < b) {E : ℕ → ℝ → ℝ → Ω → ℝ}
    (past : ∀ n s x, Measurable[F (s-400*scale n).toNNReal] (E n s x))
    (clk : clockInput P F u v a.val γ b (powerIndex a.val γ) E)
    (mix : ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ w ∂P,
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState X (powerIndex a.val γ) (scale n) s x w) ∧
      max (E n s x w) 0 ≤ heatControl*mixedMoment (startState Y (powerIndex a.val γ) (scale n) s x w)) :
    offInput P X (powerIndex a.val γ) E ∧ offInput P Y (powerIndex a.val γ) E := by
  have px := jump_weak_heat hx sx
  have py := jump_weak_heat hy sy
  exact secant_uniform_off_input (jump_actual_law.{v} (a:=a) sx.admissible) a.property.1 a.property.2.le
    sx.admissible.1 sx.admissible.2 hc bands px.1 py.1 px.2.2.1 py.2.2.1 hb past clk mix

end Unified.Local18
#print axioms Unified.Local18.secant_uniform_off_input
#print axioms Unified.Local18.white_secant_uniform_off_input
#print axioms Unified.Local18.jump_secant_uniform_off_input

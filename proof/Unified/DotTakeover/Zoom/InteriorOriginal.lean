import Unified.DotTakeover.Zoom.InteriorLevels

/-! Original uniform-interior-zoom-return.  Both statements are conditional.
The first uses the original box-return estimate on the physical law.
The second obtains that estimate from the same spectral witness as the
rectangle proof, without requiring any rectangle or regularization data. -/

noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open Unified.DotTakeover.BoxTail (Kbox auxiliary)
open SHEUnified.R5B (S)
open scoped Topology
namespace Unified.DotTakeover.Zoom
universe v

/-- The strict indicator is evaluated on the zoom of the state at time 1-b. -/
theorem readQ_inside (K : Law) (k b L ε : ℝ) (μ : FM) :
    readQ K focus k b ((inside L ε).indicator fun _ => (1:ℝ)) μ =
      (full K k b μ).real (inside L ε) := by
  rw [← full_read (measurable_const.indicator (inside_meas L ε)), act,
    integral_indicator (inside_meas L ε), setIntegral_const, smul_eq_mul, mul_one]

/-- The same infimum as the rectangle input, expressed using the box and
    the physical expectation from the box-return theorem. -/
theorem interiorConclusion_iff_readQ (K : Law) (k ρ : ℝ) :
    InteriorConclusion K k ρ ↔
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε cL bL : ℝ, 0 < ε ∧ 0 < cL ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, cL * b^ρ ≤ sInf ((fun μ =>
        readQ K focus k b ((inside L ε).indicator fun _ => (1:ℝ)) μ) '' Kbox (2*L)) := by
  simp_rw [readQ_inside]
  rfl

/-- Given original box-return. Fixed-ratio access and composition are
    proved for this very law in `interior_at`, including the case b = bL. -/
theorem uniform_interior_zoom_return_literal {K : Law} {α γ ρ : ℝ}
    (law : actualLaw.{v} K α γ)
    (ret : ∀ {A : ℝ}, 0 < A → (Kbox A).Nonempty →
      ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ u ∈ Ioc (0:ℝ) 1,
        d * u^ρ ≤ sInf ((fun μ => readQ K focus (powerIndex α γ) u
          ((Kbox M).indicator fun _ => (1:ℝ)) μ) '' Kbox A)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε cL bL : ℝ, 0 < ε ∧ 0 < cL ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, cL * b^ρ ≤ sInf ((fun μ =>
        readQ K focus (powerIndex α γ) b
          ({ν : FM | L⁻¹ < moment ν 1 ∧ moment ν 128 < L - 2*ε}.indicator
            fun _ => (1:ℝ)) μ) '' Kbox (2*L)) :=
  (interiorConclusion_iff_readQ K (powerIndex α γ) ρ).mp
    (uniform_interior_zoom_return law ret)

/-- Only the spectral clauses used in the existing box-return proof remain.
    The extension agrees with F on every finite measure. -/
theorem uniform_interior_zoom_return_literal_of_spectral {K : Law} {α γ ρ : ℝ}
    (law : actualLaw.{v} K α γ)
    {F : FM → ℝ} (mf : Measurable F) (zero : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (pos : positiveBoxes F)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b F μ = b^ρ*F μ)
    {G : Measure ℝ → ℝ} (agree : ∀ μ : FM, G μ.toMeasure = F μ)
    (levels : ∀ L : ℝ, ∀ (s : ℕ → S L) (x : S L),
      Unified.Theory06.Vague.realVague (fun n => (s n).val) x.val →
      Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val)))
    {C₀ C : ℝ} (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) b wide μ ≤ C₀*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b (auxiliary l m) μ ≤
        C*b^ρ*(wide μ + auxiliary l m μ)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε cL bL : ℝ, 0 < ε ∧ 0 < cL ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, cL * b^ρ ≤ sInf ((fun μ =>
        readQ K focus (powerIndex α γ) b
          ({ν : FM | L⁻¹ < moment ν 1 ∧ moment ν 128 < L - 2*ε}.indicator
            fun _ => (1:ℝ)) μ) '' Kbox (2*L)) :=
  uniform_interior_zoom_return_literal law
    (wide_from_spectral law mf zero nn unit (levels_to_box_extension agree levels)
      pos eig hc₀ hc main family)

end Unified.DotTakeover.Zoom

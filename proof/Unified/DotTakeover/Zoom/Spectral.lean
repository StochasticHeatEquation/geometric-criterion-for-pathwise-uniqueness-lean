import Unified.DotTakeover.Zoom.Interior
import Unified.DotTakeover.BoxSpectralBridge

/- Exact input of L06's spectral-to-box-return adapter. Its heat law
   comes from the physical solution, including the zero start. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open Unified.DotTakeover.BoxTail (SpectralExtension auxiliary)
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.DotTakeover.Zoom
universe v

theorem wide_from_spectral {Q : Law} {α γ ρ : ℝ} (a : actualLaw.{v} Q α γ)
    {F : FM → ℝ} (mf : Measurable F) (hf : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (hext : SpectralExtension F) (pos : positiveBoxes F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ Q focus (powerIndex α γ) b F μ = b^ρ*F μ)
    {C0 C : ℝ} (hc0 : 0 ≤ C0) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ Q focus (powerIndex α γ) b wide μ ≤ C0*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ Q focus (powerIndex α γ) b (auxiliary l m) μ ≤
        C*b^ρ*(wide μ+auxiliary l m μ)) :
    WideReturn Q (powerIndex α γ) ρ := by
  let : ∀ t, IsMarkovKernel (Q t) := SHEUnified.ZoomAccess.actual_markov a
  have heat : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead Q b μ :=
    fun b hb μ => ((actual_states a).1 μ).heat b hb
  intro A hA ne
  exact BoxTail.box_return_from_spectral heat mf hf nn unit hext pos eigen hc0 hc main family hA ne

theorem uniform_interior_zoom_return_from_spectral {Q : Law} {α γ ρ : ℝ} (a : actualLaw.{v} Q α γ)
    {F : FM → ℝ} (mf : Measurable F) (hf : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (hext : SpectralExtension F) (pos : positiveBoxes F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ Q focus (powerIndex α γ) b F μ = b^ρ*F μ)
    {C0 C : ℝ} (hc0 : 0 ≤ C0) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ Q focus (powerIndex α γ) b wide μ ≤ C0*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ Q focus (powerIndex α γ) b (auxiliary l m) μ ≤
        C*b^ρ*(wide μ+auxiliary l m μ)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε C bL : ℝ, 0 < ε ∧ 0 < C ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, C*b^ρ ≤ sInf ((fun μ =>
        (full Q (powerIndex α γ) b μ).real (inside L ε)) '' Local18.box (2*L)) := by
  exact uniform_interior_zoom_return a
    (wide_from_spectral a mf hf nn unit hext pos eigen hc0 hc main family)

end Unified.DotTakeover.Zoom

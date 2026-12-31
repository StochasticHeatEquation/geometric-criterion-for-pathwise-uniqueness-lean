import Unified.DotTakeover.BoxReturnConditional
import Unified.DotTakeover.BoxReturnFloor

/-!
Composition with the existing L06 tail in the pinned production root.
The same function and physical kernel are used in every assertion.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open SHEUnified.R5B (S ExtendsOn)
open SHEUnified.EigenBridge (charts)
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v w
variable {K : Law} {α γ ρ k : ℝ} {F : FM → ℝ}

/-- This consumes exactly the output type of the upstream L06 proof. -/
theorem tail_input
    (h : ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ) : Tail F := by
  obtain ⟨e,_,mono,lim,off⟩ := h
  exact ⟨e,mono,lim,fun L _ => off L⟩

/-- A single C_D for all exponents is more than is required at D = 128. -/
theorem wider128_of_family
    (family : ∀ D : ℝ, 128 ≤ D → ∃ C : ℝ,
      ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8, ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM,
        let V' := fun ν => Physical.moment ν D ^ l * (1 + Physical.moment ν 1)^(-m)
        readQ K focus k b V' μ ≤ C * b^ρ * (wide μ + V' μ)) :
    Wider128 K k ρ := by
  obtain ⟨C,h⟩ := family 128 le_rfl
  exact fun l hl m hm => ⟨C,h l hl m hm⟩

theorem production_inputs (a : actualLaw.{v} K α γ)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    (ext : SpectralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b F μ = b^ρ * F μ)
    (wider : Wider128 K (powerIndex α γ) ρ) :
    SpectralClauses K (powerIndex α γ) ρ F ∧ Tail F := by
  refine ⟨clauses_of_access a mf hz nn unit ?_ eigen wider,
    tail_input (box_eigenfunction_tail_from_spectral hz nn unit ext)⟩
  obtain ⟨G,cont,agree⟩ := ext
  exact fun L hL => ⟨G L,cont L hL,agree L⟩

/-- V8 box return for the actual common power law, conditional only on the
displayed spectral witness clauses. The floor and all integrabilities are proved. -/
theorem box_return_production (a : actualLaw.{v} K α γ)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    (ext : SpectralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b F μ = b^ρ * F μ)
    (wider : Wider128 K (powerIndex α γ) ρ)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      cA * b^ρ ≤ sInf ((fun μ => readQ K focus (powerIndex α γ) b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  obtain ⟨s,tail⟩ := production_inputs a mf hz nn unit ext eigen wider
  exact box_return_of_tail a s tail hA ne

/-- Concrete equations.  The index none is Gaussian, some δ is the
marked stable equation of index δ.  The kernel at universe zero gives the
same conditional transition on all original solution spaces. -/
theorem box_return_physical {i : Option Stable.Index}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    (ext : SpectralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{0} i hg) focus
      (powerIndex (orderedAlpha i) γ) b F μ = b^ρ * F μ)
    (wider : Wider128 (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) ρ) :
    let Q := orderedKernel.{0} i hg
    let k := powerIndex (orderedAlpha i) γ
    SHEUnified.ZoomBridge.OriginalFamily.{w} Q (orderedAlpha i) γ ∧ scaleLaw Q k ∧
    (∀ b ∈ Ioc (0:ℝ) 1, radiusLimit (transition Q k b) (b^ρ) ∧
      radius (transition Q k b) = b^ρ) ∧
    ∀ A : ℝ, 0 < A → (Kbox A).Nonempty → ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧
      ∀ b ∈ Ioc (0:ℝ) 1, cA * b^ρ ≤ sInf ((fun μ => readQ Q focus k b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  have a := ordered_actual.{0} (i:=i) hg
  obtain ⟨s,tail⟩ := production_inputs a mf hz nn unit ext eigen wider
  exact ⟨SHEUnified.ZoomBridge.original_family hg
      (fun _ t => SHEUnified.ZoomAccess.actual_same t a),
    SHEUnified.ZoomAccess.scaleFromLaw a (actual_scaling a),
    fun _ hb => radius_of_witness a s hb,fun _ hA ne => box_return_of_tail a s tail hA ne⟩

/-- Direct downstream signature for the chart version of the spectral witness. -/
theorem box_return_from_charts (a : actualLaw.{v} K α γ)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    {G : ∀ L, S L → ℝ} (ext : ExtendsOn charts F G)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b F μ = b^ρ * F μ)
    (wider : Wider128 K (powerIndex α γ) ρ) :
    Unified.DotTakeover.Zoom.WideReturn K (powerIndex α γ) ρ :=
  fun hA ne => box_return_production a mf hz nn unit
    (spectralExtension_of_extendsOn ext) eigen wider hA ne

end Unified.DotTakeover.BoxReturnOriginal

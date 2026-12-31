import L14SpectralFull

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical Unified.Theory14.StrictVisits
open Unified.Theory06
namespace SHEUnified.Group12
universe v
variable {α γ : ℝ} {i : Option Stable.Index}

/-- A single simultaneous conclusion. The dyadic scale is fixed explicitly.
The F of the statement is the eigenfunction, while ZoomHits.H is the hit law. -/
theorem spectral_literal_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    let k := powerIndex α γ
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      actualLaw.{0} K α γ ∧ (∀ J, actualLaw.{v} J α γ → J = K) ∧
      ZoomBridge.OriginalFamily.{v} K α γ ∧
      (ρ ∈ Ioo (0:ℝ) (1/2) ∧ Measurable F ∧ F 0 = 0 ∧
       (∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ) ∧
       HasWeightedNorm V (fun μ => F μ.val) 1 ∧ positiveBoxes F ∧
       (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s F μ = s ^ ρ * F μ) ∧
       (∃ R : ℝ, 0 ≤ R ∧ spectralHolder F R (1/8)) ∧
       (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (1/2:ℝ) 1, ∀ μ : FM,
         Integrable (fun ν => F ν ^ 2) (full K k s μ) ∧
         readQ K focus k s (fun ν => F ν ^ 2) μ ≤ C * wide μ ^ 2) ∧
       (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
         readQ K focus k s wide μ ≤ C * s^ρ * wide μ) ∧
       (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ s ∈ Ioc (0:ℝ) 1,
         l * s^ρ ≤ readQ K focus k s Ratio.testJ Ratio.atom.val ∧
         readQ K focus k s Ratio.testJ Ratio.atom.val ≤ u * s^ρ) ∧
       (∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M, readQ K focus k (1/1024:ℝ) wide μ ≤ (1/1024:ℝ)^(3/2:ℝ) * wide μ) ∧
       (∃ C : ℝ, 0 < C ∧ ∀ μ, ZoomHits.H K 1 μ ≤ C * wide μ) ∧
       (∀ L : ℝ, 0 < L → (lateBox L).Nonempty → 0 < sInf (ZoomHits.H K 1 '' lateBox L)) ∧
       ∀ c ∈ Ioo (0:ℝ) (1/16), zoomAccess K k c) ∧
      (⨆ μ : State, F μ.val / wide μ.val) = 1 ∧
      (1/1024 : ℝ) = (1/2:ℝ)^10 ∧
      (∀ μ : FM, G μ.toMeasure = F μ) ∧
      (∀ L : ℝ, ∀ (s : ℕ → R5B.S L) (x : R5B.S L),
         Vague.realVague (fun n => (s n).val) x.val →
         Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val))) ∧
      ∀ D : ℝ, 128 ≤ D → ∃ B : ℝ, 0 ≤ B ∧
        ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
          ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
            readQ K focus k s (otherWeight D l m) μ ≤
              B * s^ρ * (wide μ + otherWeight D l m μ) :=
  spectral_full.{v} ha hg

/-- The ordered physical kernel and one fixed extension work for every
locally finite vaguely convergent sequence with a common Y bound. -/
theorem ordered_spectral_data (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} (orderedAlpha i) γ K ρ F G ∧
      ρ ∈ Ioo (0:ℝ) (1/2) ∧ Measurable F ∧ F 0 = 0 ∧
      (∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ) ∧ positiveBoxes F ∧
      (∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b F μ = b ^ ρ * F μ) ∧
      (∀ μ : FM, G μ.toMeasure = F μ) ∧
      (∀ L : ℝ, ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
        (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
        (∀ n, Vague.withinY (q n) L) → Vague.withinY μ L → Vague.realVague q μ →
        Tendsto (fun n => G (q n)) atTop (𝓝 (G μ))) ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K k b := by
  obtain ⟨ρ,F,G,w,sm⟩ := ordered_spectral_full.{v} hg
  have w' := w
  obtain ⟨_,_,_,⟨hr,mh,hz,hw,_,hb,he,_⟩,_,_,ext,lev,_⟩ := w
  refine ⟨ρ,F,G,?_,hr,mh,hz,hw,hb,he,ext,?_,sm⟩
  · exact w'
  intro L q μ mQ mμ yQ yμ h
  exact lev L (fun n => ⟨q n,mQ n,yQ n⟩) ⟨μ,mμ,yμ⟩ h

end SHEUnified.Group12
end
#check @SHEUnified.Group12.spectral_literal_full
#print axioms SHEUnified.Group12.spectral_literal_full
#check @SHEUnified.Group12.ordered_spectral_data
#print axioms SHEUnified.Group12.ordered_spectral_data

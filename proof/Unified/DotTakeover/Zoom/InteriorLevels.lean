import Unified.DotTakeover.Zoom.Spectral

/- The body depends only on the V8 spectral clauses that are read by L06.
   The physical semigroup and the one-step open-set estimate are from Interior. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.R5B (S levelMetric vague_level_metric_equiv)
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.Zoom
universe v

/-- The literal infimum in uniform-interior-zoom-return. -/
def InteriorConclusion (K : Law) (k ρ : ℝ) : Prop :=
  ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε C bL : ℝ, 0 < ε ∧ 0 < C ∧ 0 < bL ∧
    ∀ b ∈ Ioc (0:ℝ) bL, C*b^ρ ≤ sInf ((fun μ =>
      (full K k b μ).real (inside L ε)) '' Local18.box (2*L))

/-- The fixed access ratio is arbitrary in the open interval. Every lower
    bound is pointwise, simultaneous in the starting state and in b. -/
def InteriorAtRatio (K : Law) (k ρ c : ℝ) : Prop :=
  ∃ L₀ : ℝ, ∀ L ≥ L₀, (Local18.box (2*L)).Nonempty ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) c, ∀ μ ∈ Local18.box (2*L),
      C*b^ρ ≤ (full K k b μ).real (inside L ε)

theorem InteriorAtRatio.to_paper {K : Law} {k ρ c : ℝ}
    (h : InteriorAtRatio K k ρ c) (hc : 0 < c) : InteriorConclusion K k ρ := by
  obtain ⟨L₀,row⟩ := h
  refine ⟨L₀,fun L hL => ?_⟩
  obtain ⟨ne,ε,C,he,hC,p⟩ := row L hL
  refine ⟨ε,C,c,he,hC,hc,fun b hb => le_csInf (ne.image _) ?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact p b hb μ hμ

/-- Restrict the same global extension to the level spaces used by L06. -/
theorem levels_to_box_extension {H : FM → ℝ} {G : Measure ℝ → ℝ}
    (agree : ∀ μ : FM, G μ.toMeasure = H μ)
    (levels : ∀ L : ℝ, ∀ (s : ℕ → S L) (x : S L),
      Unified.Theory06.Vague.realVague (fun n => (s n).val) x.val →
      Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val))) :
    BoxTail.SpectralExtension H := by
  refine ⟨fun (L : ℝ) (x : S L) => G x.val,?_,?_⟩
  · intro L _
    let _ := levelMetric L
    apply continuous_iff_seqContinuous.mpr
    intro s x hs
    exact levels L s x ((vague_level_metric_equiv L s x).mp hs)
  intro L a
  exact agree a.val

/-- Use the original wide family at D = 128. No continuity on all finite
    measures or global uniformity in D is assumed. -/
theorem interior_from_spectral_clauses {K : Law} {α γ ρ : ℝ} (a : actualLaw.{v} K α γ)
    {H : FM → ℝ} (mh : Measurable H) (zero : H 0 = 0) (nn : ∀ μ, 0 ≤ H μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => H x.val) 1)
    (pos : positiveBoxes H)
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) b H μ = b^ρ*H μ)
    {G : Measure ℝ → ℝ} (agree : ∀ μ : FM, G μ.toMeasure = H μ)
    (levels : ∀ L : ℝ, ∀ (s : ℕ → S L) (x : S L),
      Unified.Theory06.Vague.realVague (fun n => (s n).val) x.val →
      Tendsto (fun n => G (s n).val) atTop (𝓝 (G x.val)))
    {C₀ C : ℝ} (hc₀ : 0 ≤ C₀) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) b wide μ ≤ C₀*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
        readQ K focus (powerIndex α γ) b (BoxTail.auxiliary l m) μ ≤
          C*b^ρ*(wide μ+BoxTail.auxiliary l m μ)) :
    ∀ c ∈ Ioo (0:ℝ) (1/16), InteriorAtRatio K (powerIndex α γ) ρ c := by
  have extension := levels_to_box_extension (H:=H) (G:=G) agree levels
  have ret : WideReturn K (powerIndex α γ) ρ := wide_from_spectral a mh zero nn unit extension pos eig hc₀ hc main family
  intro c hc'
  exact interior_at a ret hc'

end Unified.DotTakeover.Zoom

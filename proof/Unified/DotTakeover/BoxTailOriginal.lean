import Unified.DotTakeover.BoxTail
noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal ContDiff CompactlySupported
namespace Unified.DotTakeover.BoxTail
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.R5B SHEUnified.EigenBridge
open Unified.Theory06.Vague (Part)
set_option maxHeartbeats 2000000

/-- The manuscript normalization, literally the supremum over nonzero
finite measures of F divided by the physical V weight. -/
def LiteralNorm (F : FM → ℝ) : Prop :=
  (⨆ μ : Unified.Local17.Physical.State, F μ.val / wide μ.val) = 1

theorem literal_norm_bound {F : FM → ℝ} (h0 : F 0 = 0)
    (hn : ∀ μ, 0 ≤ F μ) (h : LiteralNorm F) :
    ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ := by
  intro μ
  refine ⟨hn μ,?_⟩
  by_cases hz : μ = 0
  · rw [hz,h0]
    exact wide_nonneg _
  let a : Unified.Local17.Physical.State := ⟨μ,hz⟩
  let r : Unified.Local17.Physical.State → ℝ := fun x => F x.val / wide x.val
  have h' : (⨆ x, r x) = 1 := h
  have hb : BddAbove (range r) := by
    by_contra hn'
    have e : (⨆ x, r x) = 0 := (csSup_of_not_bddAbove hn').trans Real.sSup_empty
    linarith
  have hp : 0 < wide μ := by
    unfold wide
    exact mul_pos (Real.rpow_pos_of_pos (y_pos hz) _) (Real.rpow_pos_of_pos (by linarith [z_nonneg μ]) _)
  have e := le_ciSup hb a
  rw [h'] at e
  simpa only [one_mul] using (div_le_iff₀ hp).mp (show F μ / wide μ ≤ 1 from by simpa [r,a] using e)

/-- Each positive Y128 level has its own actual vague-continuous extension
to locally finite measures. No compatibility across levels is required. -/
def LiteralExtension (F : FM → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ G : S L → ℝ,
    (let _ := levelMetric L; Continuous G) ∧ ∀ a : Part L, G (finite L a) = F a

theorem literal_extension {F : FM → ℝ} (h0 : F 0 = 0)
    (h : LiteralExtension F) : SpectralExtension F := by
  classical
  let G (L : ℝ) : S L → ℝ := if hp : 0 < L then Classical.choose (h L hp) else fun _ => 0
  refine ⟨G,?_,?_⟩
  · intro L hp
    dsimp only [G]
    rw [dif_pos hp]
    exact (Classical.choose_spec (h L hp)).1
  · intro L a
    by_cases hp : 0 < L
    · dsimp only [G]
      rw [dif_pos hp]
      exact (Classical.choose_spec (h L hp)).2 a
    · have he : a.val = 0 := by
        by_contra hn
        have hy := y_pos hn
        have hl : moment a.val 128 ≤ L := a.property
        linarith
      simp only [G,dif_neg hp,he,h0]

/-- Literal box-eigenfunction-tail. The only data are exactly the
normalization, sign, zero, and levelwise extension clauses of the original
spectral proposition. The eigenvalue and kernel equations are unused. -/
theorem box_eigenfunction_tail_original (F : FM → ℝ)
    (h0 : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ) (h : LiteralNorm F)
    (he : LiteralExtension F) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ :=
  box_eigenfunction_tail F (literal_norm_bound h0 nn h) h0 (literal_extension h0 he)

/-- Entry for the existing exact spectral witness obtained in the weighted
norm and charts formulation: actual normalization and levelwise continuation
are the same finite-measure data. -/
theorem box_eigenfunction_tail_weighted (F : FM → ℝ)
    (h0 : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (he : SpectralExtension F) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ := by
  have bound (μ : FM) : 0 ≤ F μ ∧ F μ ≤ wide μ := by
    refine ⟨nn μ,?_⟩
    by_cases hz : μ = 0
    · rw [hz,h0]
      exact wide_nonneg _
    let a : Unified.Local17.Physical.State := ⟨μ,hz⟩
    have p := unit.bound (weight_pos yp zn (1/4) 8) a
    rw [one_mul,weight_formula,abs_of_nonneg (nn μ)] at p
    exact p
  exact box_eigenfunction_tail F bound h0 he

theorem box_eigenfunction_tail_from_charts (F : FM → ℝ)
    (h0 : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    {G : ∀ L, S L → ℝ} (he : ExtendsOn charts F G) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ :=
  box_eigenfunction_tail_weighted F h0 nn unit (spectralExtension_of_extendsOn he)

/-- The four weights and K_L expressed in the original physical
moments, without any abbreviated box notation. -/
theorem box_eigenfunction_tail_expanded (F : FM → ℝ)
    (h0 : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ) (h : LiteralNorm F)
    (he : LiteralExtension F) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, ({ν : FM | L⁻¹ ≤ moment ν 1 ∧ moment ν 128 ≤ L}ᶜ).indicator F μ ≤
        e L * (moment μ 128 ^ (1/4:ℝ) * (1+moment μ 1)^(-8:ℝ) +
          moment μ 128 ^ (1/8:ℝ) * (1+moment μ 1)^(-8:ℝ) +
          moment μ 128 ^ (3/4:ℝ) * (1+moment μ 1)^(-8:ℝ) +
          moment μ 128 ^ (1/4:ℝ) * (1+moment μ 1)^(-6:ℝ)) := by
  simpa only [Kbox,W,wide,auxiliary] using box_eigenfunction_tail_original F h0 nn h he

theorem literal_norm_from_weighted {F : FM → ℝ} (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1) :
    LiteralNorm F := by
  letI := inhabited_state
  have h := unit.eq
  unfold weightedNorm at h
  unfold LiteralNorm
  simpa only [weight_formula,wide,abs_of_nonneg (nn _)] using h

theorem literal_extension_from_charts {F : FM → ℝ} {G : ∀ L, S L → ℝ}
    (he : ExtendsOn charts F G) : LiteralExtension F :=
  fun L hL => ⟨G L,he.1 L hL,he.2.1 L⟩

#print axioms box_eigenfunction_tail_expanded
#print axioms literal_norm_from_weighted
#print axioms literal_extension_from_charts

#print axioms literal_norm_bound
#print axioms literal_extension
#print axioms box_eigenfunction_tail_original
#print axioms box_eigenfunction_tail_weighted
#print axioms box_eigenfunction_tail_from_charts

end Unified.DotTakeover.BoxTail


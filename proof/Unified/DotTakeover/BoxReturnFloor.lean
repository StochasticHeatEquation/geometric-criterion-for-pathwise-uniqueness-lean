import Unified.DotTakeover.BoxReturnOriginal
import SHEUnified.ZoomAccessEvent

/-!
We can also discharge the positive infimum clause directly.  The physical
access theorem reaches a fixed positive target.  Its finite-test
neighbourhood is chosen inside a single vague compactification before
choosing the starting state in K_A.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open SHEUnified.R5B (S levelMetric finite vague_uniform_metric_transfer
  vague_level_metric_equiv metric_heine_cantor)
open SHEUnified.EigenBridge (smoothRead smoothRead_cont smoothRead_sep)
open Unified.Theory06.Vague (Part)
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v
variable {K : Law} {α γ ρ : ℝ} {F : FM → ℝ}

theorem positive_target (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1) :
    ∃ π : Physical.State, 0 < F π.val := by
  by_contra! bad
  have h : (1:ℝ) ≤ 0 := by
    apply unit.2
    rintro _ ⟨π,rfl⟩
    simp only [le_antisymm (bad π) (nn _),abs_zero,zero_div,le_refl]
  exact one_pos.not_ge h

theorem positive_access (a : actualLaw.{v} K α γ)
    {π : FM} (hne : π ≠ 0) (hp : 0 < F π)
    (ext : ∀ L : ℝ, 0 < L → ∃ G : S L → ℝ,
      (let _ := levelMetric L; Continuous G) ∧ ∀ x : Part L, G (finite L x) = F x.val)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ O : Set FM, MeasurableSet O ∧ (∀ ν ∈ O, F π / 2 ≤ F ν) ∧
      ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ Kbox A,
        p ≤ (full K (powerIndex α γ) (1/32) μ).real O := by
  let L := Physical.moment π 128 + 1
  have hL : 0 < L := add_pos (y_pos hne) one_pos
  let _ := levelMetric L
  let _ := (vague_uniform_metric_transfer (vague_level_metric_equiv L)).1
  obtain ⟨G,hG,agree⟩ := ext L hL
  have cont : Continuous G := hG
  obtain ⟨η,hη,close⟩ := (Metric.uniformContinuous_iff.mp (metric_heine_cantor cont))
    (F π/2) (half_pos hp)
  obtain ⟨m,g,δ,hδ,small⟩ := compact_tests (smoothRead L)
    (smoothRead_cont (vague_level_metric_equiv L)) (smoothRead_sep L hL) hη
  let O : Set FM := {ν | |Local18.moment ν 128 - Local18.moment π 128| < 1 ∧
    ∀ i, |Gaussian.pair ν (g i).val - Gaussian.pair π (g i).val| < δ}
  obtain ⟨_,_,mo,_,_,p,hp',hit⟩ := SHEUnified.ZoomAccess.zoom_access_event a
    (b:=1/32) (by constructor <;> norm_num) hA ne π hne
    (fun i => (g i).val) (fun i => (g i).property) 1 one_pos (fun _ => δ) (fun _ => hδ)
  refine ⟨O,mo,?_,p,hp',fun μ hμ => ?_⟩
  · intro ν hν
    have h : Physical.moment ν 128 - Physical.moment π 128 < 1 := (abs_lt.mp hν.1).2
    let x : Part L := ⟨ν,by change Physical.moment ν 128 ≤ L; unfold L; linarith only [h]⟩
    let y : Part L := ⟨π,by
      change Physical.moment π 128 ≤ Physical.moment π 128 + 1
      exact le_add_of_nonneg_right zero_le_one⟩
    have d : dist (finite L x) (finite L y) < η := small _ _ hν.2
    have r := close d
    rw [agree x,agree y,Real.dist_eq] at r
    change |F ν - F π| < F π/2 at r
    linarith only [(abs_lt.mp r).1]
  · let : ∀ t, IsMarkovKernel (K t) := SHEUnified.ZoomAccess.actual_markov a
    let : IsProbabilityMeasure (full K (powerIndex α γ) (1/32) μ) :=
      BoxTail.full_markov _ _ _ _
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hit μ hμ)

theorem box_positive_of_access (a : actualLaw.{v} K α γ)
    (nn : ∀ μ, 0 ≤ F μ) (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    (ext : ∀ L : ℝ, 0 < L → ∃ G : S L → ℝ,
      (let _ := levelMetric L; Continuous G) ∧ ∀ x : Part L, G (finite L x) = F x.val)
    (eig : EigenRead K (powerIndex α γ) ρ F)
    (A : ℝ) (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    0 < sInf (F '' Kbox A) := by
  obtain ⟨π,hπ⟩ := positive_target nn unit
  obtain ⟨O,mo,good,p,hp,access⟩ := positive_access a π.property hπ ext hA ne
  let b : ℝ := 1/32
  have hb : b ∈ Ioc (0:ℝ) 1 := by unfold b; constructor <;> norm_num
  have pb := Real.rpow_pos_of_pos hb.1 ρ
  have pos := half_pos hπ
  refine (div_pos (mul_pos pos hp) pb).trans_le (le_csInf (ne.image _) ?_)
  rintro _ ⟨μ,hμ,rfl⟩
  let Q := full K (powerIndex α γ) b μ
  let : ∀ t, IsMarkovKernel (K t) := SHEUnified.ZoomAccess.actual_markov a
  let : IsProbabilityMeasure Q := BoxTail.full_markov _ _ _ _
  obtain ⟨iF,e⟩ := eig b hb μ
  have low : F π.val / 2 * Q.real O ≤ ∫ ν in O, F ν ∂Q :=
    setIntegral_ge_of_const_le_real mo (measure_ne_top _ _) good iF.integrableOn
  rw [div_le_iff₀' pb,← e]
  exact (mul_le_mul_of_nonneg_left (access μ hμ) pos.le).trans
    (low.trans (setIntegral_le_integral iF (ae_of_all _ nn)))

/-- Start only with nonnegativity, normalization, measurability, the
per-level vague extension, the eigenrelation and the D = 128 wider family. -/
theorem clauses_of_access (a : actualLaw.{v} K α γ)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Physical.V (fun x => F x.val) 1)
    (ext : ∀ L : ℝ, 0 < L → ∃ G : S L → ℝ,
      (let _ := levelMetric L; Continuous G) ∧ ∀ x : Part L, G (finite L x) = F x.val)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM, readQ K focus (powerIndex α γ) b F μ = b^ρ * F μ)
    (wider : Wider128 K (powerIndex α γ) ρ) :
    SpectralClauses K (powerIndex α γ) ρ F := by
  have eig := eigen_from_spectral (heat_of_actual a) mf (norm_bound_from_spectral hz nn unit) eigen
  exact ⟨mf,hz,nn,unit,box_positive_of_access a nn unit ext eig,eigen,wider⟩

end Unified.DotTakeover.BoxReturnOriginal

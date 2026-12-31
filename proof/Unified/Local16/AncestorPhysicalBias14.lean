import Unified.Local16.AncestorGrouping14
import Unified.Local16.Normalized

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  {ρ : Measure E}

/-- Transfer the exact tilted probability through a measure-preserving
physical common noise record. This does not replace the physical law. -/
theorem tilted_map {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (r : E → ℝ) (hr : Measurable r) (R : Ω → ℝ)
    (he : R =ᵐ[P] r ∘ N) :
    MeasurePreserving N (Unified.Laplace30.tilted P R) (Unified.Laplace30.tilted ρ r) := by
  refine ⟨hN.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply hN.measurable hA,Unified.Laplace30.tilted,Unified.Laplace30.tilted,
    withDensity_apply _ (hN.measurable hA),withDensity_apply _ hA,
    ← lintegral_indicator (hN.measurable hA),← lintegral_indicator hA,← hN.map_eq,
    lintegral_map (hr.ennreal_ofReal.indicator hA) hN.measurable]
  apply lintegral_congr_ae
  filter_upwards [he] with w hw
  by_cases h : N w ∈ A
  · rw [indicator_of_mem (show w ∈ N ⁻¹' A from h),indicator_of_mem h]
    rw [hw]
    rfl
  · rw [indicator_of_notMem (show w ∉ N ⁻¹' A from h),indicator_of_notMem h]

section Actual
variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  [F.IsComplete P] [F.IsRightContinuous]
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem mass_real (μ : FM) : μ.toMeasure.real univ = (μ.mass:ℝ) := by
  rw [Measure.real,← FiniteMeasure.ennreal_mass]
  rfl

/-- This is the true standard mass-difference martingale under the
ordinary actual Gaussian OR marked regularized equation. -/
theorem regular_pair_ratio {a γ : ℝ} {b : SHEClosed.Conditional.Scheme a}
    {d : ClockRoot.Driver P F a} {μ ν : FM}
    (hx : SchemePath d b γ μ X u) (hy : SchemePath d b γ ν Y v) (M : ℝ) :
    Martingale (ratio X Y M) F P := by
  have hX := (regularized_bounds hx (le_refl μ.mass)).1.heat.martingale
  have hY := (regularized_bounds hy (le_refl ν.mass)).1.heat.martingale
  have h := (hX.sub hY).smul M⁻¹
  have e : ratio X Y M = M⁻¹ • (RegularizedBounds.mass X-RegularizedBounds.mass Y) := by
    funext t w
    simp only [ratio,massDifference,RegularizedBounds.mass,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [e]
  exact h

/-- The canonical label-tree root gap is precisely the physical
ordered gap state, a.e. at every true time. -/
theorem physical_gap {N : Ω → E} (p : FM × FM)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (N w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (N w) = Y t w)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) :
    ∀ᵐ w ∂P, ∀ t, gap (rootPair f p t (N w)) = gapState X Y t w := by
  filter_upwards [hx,hy,ho] with w hwx hwy hwo
  intro t
  have e : rootPair f p t (N w) = (Y t w,X t w) := Prod.ext (hwy t) (hwx t)
  rw [e]
  apply Subtype.ext
  change (gap (Y t w,X t w)).toMeasure = _
  rw [gap_toMeasure _ (hwo t)]
  rfl

theorem physical_bias_map {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hf : Measurable f) (p : FM × FM)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (N w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (N w) = Y t w)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (t : ℝ≥0) (M : ℝ) :
    MeasurePreserving N (Bias.law P (ratio X Y M) t) (rootBias ρ f p t M) := by
  have he : ratio X Y M t =ᵐ[P] rootDensity f p t M ∘ N := by
    filter_upwards [hx,hy,ho] with w hwx hwy hwo
    change ratio X Y M t w = rootDensity f p t M (N w)
    have e : rootPair f p t (N w) = (Y t w,X t w) := Prod.ext (hwy t) (hwx t)
    rw [rootDensity,e,gap_real _ (hwo t) univ,mass_real,mass_real]
    rfl
  exact tilted_map hN _ (rootDensity_meas hf p t M) _ he

/-- Actual normalized original gap observable. Zero gap is given zero,
with no division by a random mass in the proof of the likelihood change. -/
def rootPi (f : Reader E) (p : FM × FM) (s : ℝ≥0) (B : Set ℝ) (z : E) : ℝ≥0∞ :=
  let g := (gap (rootPair f p s z)).toMeasure
  (g univ)⁻¹ * g B

theorem rootPi_meas (hf : Measurable f) (p : FM × FM) (s : ℝ≥0)
    {B : Set ℝ} (hB : MeasurableSet B) : Measurable (rootPi f p s B) := by
  have hg : Measurable (fun z => (gap (rootPair f p s z)).toMeasure) :=
    measurable_subtypeVal.comp (gap_meas.comp ((readPair_meas hf s).comp measurable_prodMk_left))
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hg).inv.mul
    ((Measure.measurable_coe hB).comp hg)

theorem rootPi_le_one (p : FM × FM) (s : ℝ≥0) (B : Set ℝ) (z : E) :
    rootPi f p s B z ≤ 1 := by
  let g := (gap (rootPair f p s z)).toMeasure
  change (g univ)⁻¹ * g B ≤ 1
  calc
    _ ≤ (g univ)⁻¹ * g univ := mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) (by positivity)
    _ ≤ 1 := ENNReal.inv_mul_le_one _

/-- The normalized observable agrees exactly with the actual original
physical π_s(B) on the common realization (including zero gap). -/
theorem physical_rootPi {N : Ω → E} (p : FM × FM)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (N w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (N w) = Y t w)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (s : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    ∀ᵐ w ∂P, rootPi f p s B (N w) = normalized X Y s (B.indicator 1) w := by
  filter_upwards [physical_gap p hx hy ho] with w hw
  unfold rootPi normalized
  rw [hw s]; dsimp only; rw [lintegral_indicator_one hB]

/-- Physical likelihood change at the actual deterministic cut, exactly
the original normalized gap expectation from the already proved mass
martingale. This lemma applies to both actual noise branches. -/
theorem physical_cut_normalized {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hf : Measurable f) (p : FM × FM)
    (hx : ∀ᵐ w ∂P, ∀ t, readState f p.2 t (N w) = X t w)
    (hy : ∀ᵐ w ∂P, ∀ t, readState f p.1 t (N w) = Y t w)
    (hord : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (hadX : Adapted F X) (hadY : Adapted F Y) {M : ℝ} (hM : 0 < M)
    (hmart : Martingale (ratio X Y M) F P)
    {s T : ℝ≥0} (hst : s ≤ T) {B : Set ℝ} (hB : MeasurableSet B)
    {A : Set E} (hA : MeasurableSet A) {A' : Set Ω} (hA' : MeasurableSet[F s] A')
    (heA : ∀ᵐ w ∂P, (N w ∈ A) ↔ w ∈ A') :
    (∫⁻ z in A, rootPi f p s B z ∂rootBias ρ f p T M) =
      (ENNReal.ofReal M)⁻¹ * ∫⁻ z in A, (gap (rootPair f p s z)).toMeasure B ∂ρ := by
  have hQ := physical_bias_map hN hf p hx hy hord T M
  have habs : Bias.law P (ratio X Y M) T ≪ P := withDensity_absolutelyContinuous _ _
  have e1 : (∫⁻ z in A, rootPi f p s B z ∂rootBias ρ f p T M) =
      ∫⁻ w in A', normalized X Y s (B.indicator 1) w ∂Bias.law P (ratio X Y M) T := by
    rw [← lintegral_indicator hA,← lintegral_indicator (F.le s A' hA'),← hQ.map_eq,
      lintegral_map ((rootPi_meas hf p s hB).indicator hA) hQ.measurable]
    apply lintegral_congr_ae
    filter_upwards [heA.filter_mono habs.ae_le,(physical_rootPi p hx hy hord s hB).filter_mono habs.ae_le] with w hw hp
    by_cases hh : N w ∈ A
    · rw [indicator_of_mem hh,indicator_of_mem (hw.mp hh),hp]
    · rw [indicator_of_notMem hh,indicator_of_notMem (fun ha => hh (hw.mpr ha))]
  have e2 : (∫⁻ z in A, (gap (rootPair f p s z)).toMeasure B ∂ρ) =
      ∫⁻ w in A', ∫⁻ y, (B.indicator 1) y ∂(gapState X Y s w).toMeasure ∂P := by
    have hgm : Measurable (fun z => (gap (rootPair f p s z)).toMeasure B) :=
      (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp
        (gap_meas.comp ((readPair_meas hf s).comp measurable_prodMk_left)))
    simp_rw [lintegral_indicator_one hB]
    rw [← lintegral_indicator hA,← lintegral_indicator (F.le s A' hA'),← hN.map_eq,
      lintegral_map (hgm.indicator hA) hN.measurable]
    apply lintegral_congr_ae
    filter_upwards [heA,physical_gap p hx hy hord] with w hw hg
    by_cases hh : N w ∈ A
    · rw [indicator_of_mem hh,indicator_of_mem (hw.mp hh),hg s]
    · rw [indicator_of_notMem hh,indicator_of_notMem (fun ha => hh (hw.mpr ha))]
  rw [e1,e2]
  exact project_normalized hadX hadY hord hM hmart hst hA' (measurable_const.indicator hB)
end Actual

#print axioms tilted_map
#print axioms regular_pair_ratio
#print axioms physical_gap
#print axioms physical_bias_map
#print axioms rootPi_le_one
#print axioms physical_rootPi
#print axioms physical_cut_normalized
end Unified.Local16.Ancestor14

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-! Deterministic and Fatou steps of the global clock argument. Estimates for
stopped approximations are explicit inputs, not supplied by this file. -/
noncomputable section
namespace Unified.Clock

def Below (X : ℝ≥0 → FiniteMeasure ℝ) (T : ℝ≥0) (L : ℕ) : Prop :=
  ∀ t ∈ Icc 0 T, ((X t).mass : ℝ) < L

theorem below_some_level {X : ℝ≥0 → FiniteMeasure ℝ} (hx : IsCadlag X) (T : ℝ≥0) :
    ∃ L : ℕ, Below X T L := by
  have h := hx.continuous_comp (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
  obtain ⟨b, hb⟩ := (isBounded_image_of_isCadlag_of_isCompact h
    (isCompact_Icc (a := 0) (b := T))).bddAbove
  obtain ⟨L, hL⟩ := exists_nat_gt b
  exact ⟨L, fun t ht => lt_of_le_of_lt (hb ⟨t, ht, rfl⟩) hL⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Fatou applied to nonnegative random variables with eventually bounded expectations. -/
theorem liminf_finite_ae {A : ℕ → Ω → ℝ≥0∞} (hm : ∀ R, AEMeasurable (A R) P)
    (hb : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ R in atTop, (∫⁻ ω, A R ω ∂P) ≤ C) :
    ∀ᵐ ω ∂P, liminf (fun R => A R ω) atTop < ∞ := by
  obtain ⟨C, hC, h⟩ := hb
  apply ae_lt_top' (AEMeasurable.liminf hm)
  exact ((lintegral_liminf_le' hm).trans_lt (((liminf_le_limsup).trans
    (limsup_le_of_le (h := h))).trans_lt hC)).ne

def spaceTime (T : ℝ≥0) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod volume

def power (u : ℝ≥0 → Ω → ℝ → ℝ≥0) (j : ℝ) (ω : Ω) (p : ℝ × ℝ) : ℝ≥0∞ :=
  (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ j

/-- A stopped bound need only dominate the contribution on the spatial core
where the smooth cutoff equals one. The constant may depend on the mass level. -/
theorem finite_of_local_bounds {X : ℝ≥0 → Ω → FiniteMeasure ℝ} (T : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ → ℝ≥0) (j : ℝ)
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hu : ∀ᵐ ω ∂P, AEMeasurable (power u j ω) (spaceTime T))
    (A : ℕ → ℕ → Ω → ℝ≥0∞)
    (hm : ∀ L R, AEMeasurable (A L R) P)
    (hb : ∀ L, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ R in atTop, (∫⁻ ω, A L R ω ∂P) ≤ C)
    (hc : ∀ᵐ ω ∂P, ∀ L, Below (fun t => X t ω) T L → ∀ᶠ R : ℕ in atTop,
      (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power u j ω p ∂spaceTime T) ≤ A L R ω) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u j ω p ∂spaceTime T) < ∞ := by
  have hfin : ∀ᵐ ω ∂P, ∀ L, liminf (fun R => A L R ω) atTop < ∞ :=
    ae_all_iff.mpr fun L => liminf_finite_ae (hm L) (hb L)
  filter_upwards [hx, hu, hc, hfin] with ω hX hU hC hF
  obtain ⟨L, hL⟩ := below_some_level hX T
  let B (R : ℕ) := {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}
  have hB : ∀ R, MeasurableSet (B R) :=
    fun R => measurableSet_le (continuous_snd.abs.measurable) measurable_const
  let g (R : ℕ) := (B R).indicator (power u j ω)
  have hg : ∀ R, AEMeasurable (g R) (spaceTime T) := fun R => hU.indicator (hB R)
  refine lt_of_le_of_lt ?_ (hF L)
  calc
    _ ≤ ∫⁻ p, liminf (fun R => g R p) atTop ∂spaceTime T := by
      apply lintegral_mono
      intro p
      obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
      refine le_liminf_of_le (h := ?_)
      filter_upwards [eventually_ge_atTop n] with R hR
      have hp : p ∈ B R := hn.le.trans (Nat.cast_le.mpr hR)
      exact le_of_eq (indicator_of_mem hp _).symm
    _ ≤ liminf (fun R => ∫⁻ p, g R p ∂spaceTime T) atTop := lintegral_liminf_le' hg
    _ ≤ _ := by
      refine liminf_le_liminf ?_
      filter_upwards [hC L hL] with R hR
      simpa only [g, lintegral_indicator (hB R)] using hR

end Unified.Clock

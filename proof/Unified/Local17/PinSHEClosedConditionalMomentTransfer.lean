/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/MomentTransfer.lean. -/
module

public import Unified.Local17.PinSHEClosedConditionalPathRecovery
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Transfer from fixed-time densities to predictable moments

Fubini steps of `predictable-moments-proof.tex` at
18fb9f052e99a61acfba9a4222d2652071663594. The family U of fixed-time
versions need only be measurable in sample and space at each positive time.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal BoundedContinuousFunction

namespace G17Closed.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

/-- No time measurability of the family of terminal densities is required. -/
public theorem predictable_terminal_ae (P : Measure Ω) [SFinite P]
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ≥0)
    (U : ℝ → Ω → ℝ → ℝ≥0) (t : ℝ)
    {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hj : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun r => X r p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1})
    (hl : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      FiniteMeasure.toMeasure (Function.leftLim (fun r => X r p.1) p.2.toNNReal) =
        volume.withDensity (fun y => (u p.2.toNNReal p.1 y : ℝ≥0∞)))
    (hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2))
    (hU : ∀ s ∈ Ioc 0 t, Measurable (fun p : Ω × ℝ => U s p.1 p.2))
    (hd : ∀ s ∈ Ioc 0 t, ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) =
      volume.withDensity (fun y => (U s ω y : ℝ≥0∞))) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ y ∂volume, ∀ᵐ ω ∂P, u s.toNNReal ω y = U s ω y := by
  have hpath : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      Function.leftLim (fun r => X r p.1) p.2.toNNReal = X p.2.toNNReal p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (by simpa [Set.compl_ofPred] using hj.compl)]
    filter_upwards [hX] with ω hx
    have hc := (countable_measure_jumps f sep hx).image NNReal.toReal
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume), ae_restrict_mem measurableSet_Ioi]
      with s hs hpos
    exact by_contra fun hn => hs ⟨s.toNNReal, hn, Real.coe_toNNReal _ (mem_Ioi.mp hpos).le⟩
  have hright : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) =
        volume.withDensity (fun y => (u p.2.toNNReal p.1 y : ℝ≥0∞)) := by
    filter_upwards [hpath, hl] with p hp he
    rwa [hp] at he
  rw [← Measure.prod_swap] at hright
  have hh := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hright)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hh,
    ae_restrict_mem measurableSet_Ioc] with s hs hs'
  have hsu : Measurable (fun p : Ω × ℝ => u s.toNNReal p.1 p.2) :=
    hu.comp (show Measurable (fun p : Ω × ℝ => (p.1, s, p.2)) by fun_prop)
  rw [← Measure.ae_ae_comm (p := fun ω y => u s.toNNReal ω y = U s ω y)
    (measurableSet_eq_fun hsu (hU s hs'))]
  filter_upwards [hs, hd s hs'] with ω hm he
  have left : Measurable (u s.toNNReal ω) :=
    hsu.comp (show Measurable (fun y : ℝ => (ω, y)) by fun_prop)
  have right : Measurable (U s ω) :=
    (hU s hs').comp (show Measurable (fun y : ℝ => (ω, y)) by fun_prop)
  have h : (fun y => (u s.toNNReal ω y : ℝ≥0∞)) =ᵐ[volume] (fun y => (U s ω y : ℝ≥0∞)) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp (hm.symm.trans he)
  filter_upwards [h] with y hy using ENNReal.coe_injective hy

/-- A measurable fixed-time moment bound holds for the predictable field
in time-space product measure. The exponent is unchanged. -/
public theorem predictable_moment_transfer (P : Measure Ω) [SFinite P]
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ≥0)
    (U : ℝ → Ω → ℝ → ℝ≥0) (t q : ℝ) (B : ℝ → ℝ → ℝ≥0∞)
    {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hj : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun r => X r p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1})
    (hl : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      FiniteMeasure.toMeasure (Function.leftLim (fun r => X r p.1) p.2.toNNReal) =
        volume.withDensity (fun y => (u p.2.toNNReal p.1 y : ℝ≥0∞)))
    (hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2))
    (hU : ∀ s ∈ Ioc 0 t, Measurable (fun p : Ω × ℝ => U s p.1 p.2))
    (hd : ∀ s ∈ Ioc 0 t, ∀ᵐ ω ∂P, (X s.toNNReal ω : Measure ℝ) =
      volume.withDensity (fun y => (U s ω y : ℝ≥0∞)))
    (hB : Measurable (Function.uncurry B))
    (hb : ∀ s ∈ Ioc 0 t, ∀ᵐ y ∂volume,
      (∫⁻ ω, (U s ω y : ℝ≥0∞) ^ q ∂P) ^ (1 / q : ℝ) ≤ B s y) :
    ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) ^ (1 / q : ℝ) ≤ B p.1 p.2 := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ ω, (u p.1.toNNReal ω p.2 : ℝ≥0∞) ^ q ∂P) := by
    apply Measurable.lintegral_prod_right
    have hs := hu.comp (measurable_swap (α := ℝ × ℝ) (β := Ω))
    exact hs.coe_nnreal_ennreal.pow_const _
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hm.pow_const (1 / q : ℝ)) hB)).mpr
  filter_upwards [predictable_terminal_ae P X u U t f sep hX hj hl hu hU hd,
    ae_restrict_mem measurableSet_Ioc] with s hs hs'
  filter_upwards [hs, hb s hs'] with y hy hbound
  have he : (∫⁻ ω, (u s.toNNReal ω y : ℝ≥0∞) ^ q ∂P) =
      ∫⁻ ω, (U s ω y : ℝ≥0∞) ^ q ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hy] with ω hω using by rw [hω]
  rw [← he] at hbound
  exact hbound

end G17Closed.Conditional

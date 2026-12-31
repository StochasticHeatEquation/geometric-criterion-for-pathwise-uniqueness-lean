import Unified.Theory14.SourceBatch

/-! Adapted from Actual PointCloud at
0fab9adc54a82d28d8ccf9f74da9679beb8f42db. The intensity here is an
arbitrary sigma-finite measure on the original three coordinates. -/
open Filter Set MeasureTheory Unified.Stable ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Unified.Theory14.Source

abbrev Cloud := ℕ → Row

structure Patch (δ : Measure Point) where
  carrier : Set Point
  measurable : MeasurableSet carrier
  finite : δ carrier ≠ ∞

def chunk (δ : Measure Point) [SigmaFinite δ] (i : ℕ) : FiniteMeasure Point :=
  ⟨δ.restrict (disjointed (spanningSets δ) i),
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (measure_spanningSets_lt_top δ i).ne
      (measure_mono (disjointed_le ..)))⟩

theorem chunk_sum (δ : Measure Point) [SigmaFinite δ] :
    Measure.sum (fun n => (chunk δ n : Measure Point)) = δ :=
  sum_restrict_disjointed_spanningSets δ δ

theorem chunk_apply (δ : Measure Point) [SigmaFinite δ] {s : Set Point} (hs : MeasurableSet s) :
    δ s = ∑' n, (chunk δ n : Measure Point) s := by
  conv_lhs => rw [← chunk_sum δ,Measure.sum_apply _ hs]

variable {δ : Measure Point}

def cloudLaw (δ : Measure Point) [SigmaFinite δ] : Measure Cloud := Measure.infinitePi fun n => batch (chunk δ n)
instance cloud_prob (δ : Measure Point) [SigmaFinite δ] : IsProbabilityMeasure (cloudLaw δ) := by
  unfold cloudLaw
  infer_instance

def rain (ω : Cloud) : Measure Point :=
  Measure.sum fun n => ∑ i ∈ Finset.range (ω n).1, Measure.dirac ((ω n).2 i)

theorem rain_eval (s : Set Point) (hs : MeasurableSet s) (ω : Cloud) :
    rain ω s = ∑' n, (hits s (ω n):ℝ≥0∞) := by
  rw [rain,Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  simp only [sum_apply,hits,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (ω n).2 i ∈ s <;> simp [Measure.dirac_apply' _ hs,h]

theorem rain_meas (s : Set Point) (hs : MeasurableSet s) :
    Measurable (fun ω => rain ω s) := by
  simp_rw [rain_eval s hs]
  exact Measurable.tsum fun i => (measurable_of_countable _).comp
    ((hits_meas hs).comp (measurable_pi_apply i))

theorem hit_embedding : MeasurableEmbedding (fun n : ℕ => (n : ℝ≥0∞)) :=
  ⟨Nat.cast_injective,measurable_of_countable _,fun _ _ => (Set.to_countable _).image _ |>.measurableSet⟩

def tally (A : Patch δ) (ω : Cloud) : ℕ := hit_embedding.invFun (rain ω A.carrier)

theorem tally_meas (A : Patch δ) : Measurable (tally A) :=
  hit_embedding.measurable_invFun.comp (rain_meas _ A.measurable)

variable [SigmaFinite δ]

theorem hits_eventually (A : Patch δ) :
    ∀ᵐ ω ∂cloudLaw δ, ∀ᶠ n in atTop, hits A.carrier (ω n) = 0 := by
  let S := fun n => {ω : Cloud | hits A.carrier (ω n) ≠ 0}
  have hs : ∑' n, cloudLaw δ (S n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b:=δ A.carrier) A.finite ?_
    conv_rhs => rw [chunk_apply δ A.measurable]
    apply tsum_le_tsum
    intro n
    have he : MeasurableSet {r | hits A.carrier r ≠ 0} :=
      ((hits_meas A.measurable) (measurableSet_singleton 0)).compl
    change cloudLaw δ ((fun ω : Cloud => ω n) ⁻¹' {r | hits A.carrier r ≠ 0}) ≤ _
    rw [cloudLaw,← Measure.map_apply (measurable_pi_apply n) he,Measure.infinitePi_map_eval]
    exact hits_le (chunk δ n) A.measurable
  exact (ae_eventually_notMem hs).mono fun ω hw => hw.mono fun n hn => not_ne_iff.mp hn

theorem rain_finite (A : Patch δ) :
    ∀ᵐ ω ∂cloudLaw δ, ∀ᶠ N in atTop,
      rain ω A.carrier = ((∑ n ∈ Finset.range N, hits A.carrier (ω n) : ℕ):ℝ≥0∞) := by
  filter_upwards [hits_eventually A] with ω hw
  obtain ⟨n,hn⟩ := eventually_atTop.1 hw
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [rain_eval A.carrier A.measurable,Nat.cast_sum]
  exact tsum_eq_sum fun i hi => by rw [hn i (hN.trans (not_lt.mp (mt Finset.mem_range.mpr hi))),Nat.cast_zero]

theorem tally_finite (A : Patch δ) :
    ∀ᵐ ω ∂cloudLaw δ, ∀ᶠ N in atTop,
      tally A ω = ∑ n ∈ Finset.range N, hits A.carrier (ω n) := by
  filter_upwards [rain_finite A] with ω hw
  filter_upwards [hw] with N hN
  rw [tally,hN]
  exact hit_embedding.leftInverse_invFun _

theorem tally_version (A : Patch δ) :
    ∀ᵐ ω ∂cloudLaw δ, rain ω A.carrier = (tally A ω : ℝ≥0∞) := by
  filter_upwards [rain_finite A,tally_finite A] with ω hw hv
  obtain ⟨N,hN,he⟩ := (hw.and hv).exists
  rw [he,hN]

end Unified.Theory14.Source

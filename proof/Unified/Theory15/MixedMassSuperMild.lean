import Unified.Theory15.MixedMassSuperMain

/- V8 regularized-mild-proof. The pathwise L² and L¹ assertions use
   the weak equation directly, without the stopped-moment corollary. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open RegularizedBounds (mass)
namespace Unified.Theory15
open Local16.ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω} {X : Paths.Process Ω}

/-- The time, field and driver of each representation are the actual ones. -/
structure MildRead (d : Driver P F a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (u b : Paths.Field Ω) : Prop where
  predictable : Paths.PredictableField F.predictable b
  all_windows : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    (∫⁻ z in strip T, (b z.1.toNNReal ω z.2 : ℝ≥0∞)^a) < ∞ ∧
    MeasureTheory.MemLp (realField u ω) 2 (volume.restrict (strip T)) ∧
    Integrable (realField u ω) (volume.restrict (strip T))
  convolution : ∀ T : ℝ≥0, 0 < T → ∃ J,
    d.Integral Conv.basis T (Conv.integrand T 1 b) J ∧
    ∀ᵐ ω ∂P, Conv.Represents T μ u J ω ∧ Integrable (Conv.field T u ω) volume
  terminal : Terminal d μ X b
  constant_version : ConstantVersion d μ X b
  supermartingale : Supermartingale (mass X) F P
  expectation : ∀ t, (∫⁻ ω, (X t ω : Measure ℝ) univ ∂P) ≤ μ.mass
  budget : ∀ T, MassBudget P T μ u
  physical_budget : ∀ T : ℝ≥0,
    (∫⁻ ω, (∫⁻ z in strip T, (u z.1.toNNReal ω z.2 : ℝ≥0∞)) ∂P) ≤
      (T:ℝ≥0∞) * μ.toMeasure univ

variable {d : Driver P F a} {c : Scheme a}

theorem simultaneous_windows (q : d.Equation c γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ z in strip T, (amplitude c γ u z.1.toNNReal ω z.2 : ℝ≥0∞)^a) < ∞ ∧
      MeasureTheory.MemLp (realField u ω) 2 (volume.restrict (strip T)) ∧
      Integrable (realField u ω) (volume.restrict (strip T)) := by
  obtain ⟨data,_,_⟩ := constant_and_terminal q
  have hn (n : ℕ) : ∀ᵐ ω ∂P, accrued a (amplitude c γ u) ω n ≠ ∞ ∧
      MeasureTheory.MemLp (Conv.field n u ω) 2 volume := by
    obtain ⟨_,hf,J,_,hr⟩ := original q n
    exact hf.and (hr.mono fun _ hw => hw.1)
  filter_upwards [ae_all_iff.mpr hn,Conv.RootPath.field_integrable data] with ω hw hi
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  rw [← strip_eq]
  refine ⟨(accrued_mono a (amplitude c γ u) ω hn.le).trans_lt
    (lt_top_iff_ne_top.mpr (hw n).1),?_⟩
  have he : Conv.field n u ω =ᵐ[Clock.spaceTime T] realField u ω := by
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    exact indicator_of_mem (show p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (n:ℝ) from
      ⟨hp.1,hp.2.trans (by simpa using NNReal.coe_le_coe.mpr hn.le)⟩) _
  have hd : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [strip_eq]; exact Measure.restrict_le_self
  exact ⟨((hw n).2.mono_measure hd).ae_eq he,((hi n).mono_measure hd).congr he⟩

theorem equation_mild (q : d.Equation c γ μ X u) :
    MildRead d μ X u (amplitude c γ u) := by
  obtain ⟨data,_,ht⟩ := constant_and_terminal q
  obtain ⟨hc,hs,hb,hl⟩ := mixed_mass_supermartingale q
  refine ⟨SHEClosed.Actual.amplitude_pred c γ data.predictable,simultaneous_windows q,
    ?_,ht,hc,hs,hb,hl,?_⟩
  · intro T _
    obtain ⟨_,_,J,hj,hr⟩ := original q T
    exact ⟨J,hj,hr.and ((Conv.RootPath.field_integrable data).mono fun _ hw => hw T)⟩
  · intro T
    rw [← strip_eq]
    exact hl T

/-- The bounded-continuous terminal quantifier covers each smooth compact
    real function, including the identically zero test. -/
theorem smooth_test {f : ℝ → ℝ} (hf : Gaussian.IsTest f) :
    ∃ k : ℝ →ᵇ ℝ, (k : ℝ → ℝ) = f ∧ Gaussian.IsTest k := by
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf.1.continuous B hB,rfl,hf⟩

end Unified.Theory15

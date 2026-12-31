import DotLocalizedCoarse

/-! Normalize only the original increment. All intermediate increments remain unbounded. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def permitted (H C : ℝ) (p : States) : Prop :=
  avg H p.1 ≤ C ∧ 0 < amount univ p ∧ amount univ p ≤ 1

def unitSupport (π : ProbabilityMeasure ℝ) : Prop :=
  ∀ᵐ x ∂(π : Measure ℝ), x ∈ Icc (-1:ℝ) 1

theorem second_moment {π : ProbabilityMeasure ℝ} (hp : unitSupport π) :
    Integrable (fun x : ℝ => x^2) (π : Measure ℝ) ∧
      (∫ x, x^2 ∂(π : Measure ℝ)) ≤ 1 := by
  have hu : ∀ᵐ x ∂(π : Measure ℝ), x^2 ≤ 1 := by
    filter_upwards [hp] with x hx
    nlinarith [hx.1,hx.2]
  have hi : Integrable (fun x : ℝ => x^2) (π : Measure ℝ) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_id.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hu] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  refine ⟨hi,?_⟩
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) hu

theorem normalized_start {R : ℝ} (x : Located (region R 0))
    (hz : 0 < amount univ x.p) :
    ∃ π : ProbabilityMeasure ℝ, unitSupport π ∧
      x.p.2 = x.p.1 + (amount univ x.p).toNNReal • π.toFiniteMeasure := by
  let ν : State := ⟨gap x.p,inferInstance⟩
  have hm : (ν.mass:ℝ) = amount univ x.p := gap_mass x.ord _
  have hn : ν ≠ 0 := ν.mass_ne_zero_iff.mp (ne_of_gt (NNReal.coe_pos.mp (hz.trans_eq hm.symm)))
  refine ⟨ν.normalize,?_,?_⟩
  · unfold unitSupport
    rw [ν.toMeasure_normalize_eq_of_ne_zero hn]
    have hs : ∀ᵐ y ∂ν.toMeasure, y ∈ Icc (-1:ℝ) 1 := by
      have ha := x.support (region_borel R 0)
      simp only [region_zero] at ha
      exact ha
    apply ae_iff.mpr
    rw [smul_apply,ae_iff.mp hs,smul_zero]
  · rw [← hm,Real.toNNReal_coe,← ν.self_eq_mass_smul_normalize,add_comm]
    exact FiniteMeasure.toMeasure_injective (gap_add x.ord).symm

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

/-- Convexity only on ordered segments, restricted to the actual test. -/
def ConvexTest (ρ : Measure E) (f : Reader E) (t : Query) (R : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ μ ν : State, ∀ z : ℝ≥0, z ≤ 1 →
    lap ρ f t.v (t.full R ε) (μ+z • ν) ≤
      (1-(z:ℝ))*lap ρ f t.v (t.full R ε) μ + (z:ℝ)*lap ρ f t.v (t.full R ε) (μ+ν)

def HighTest (ρ : Measure E) (f : Reader E) (t : Query) (A m : ℝ) : Prop :=
  ∀ π : ProbabilityMeasure ℝ, Integrable (fun y : ℝ => y^2) (π : Measure ℝ) →
    (∫ y, y^2 ∂(π : Measure ℝ)) ≤ 1 →
    lap ρ f t.v t.unit (A.toNNReal • π.toFiniteMeasure) ≤ m/2

omit [IsProbabilityMeasure ρ] in
theorem initial_chord {t : Query} {R A : ℝ} {ε : ℝ≥0}
    (hc : ConvexTest ρ f t R ε) (hA : 1 ≤ A) {μ : State}
    {π : ProbabilityMeasure ℝ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    lap ρ f t.v (t.full R ε) (μ+z.toNNReal • π.toFiniteMeasure) ≤
      (1-z/A)*lap ρ f t.v (t.full R ε) μ +
        (z/A)*lap ρ f t.v (t.full R ε) (μ+A.toNNReal • π.toFiniteMeasure) := by
  have ha : 0 < A := by linarith
  have hn : 0 ≤ z/A := div_nonneg hz.le ha.le
  have hl : (z/A).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hn,NNReal.coe_one]
    exact (div_le_iff₀ ha).mpr (by linarith)
  have he : (z/A).toNNReal * A.toNNReal = z.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ hn,Real.coe_toNNReal _ ha.le,
      Real.coe_toNNReal _ hz.le,div_mul_cancel₀ _ ha.ne']
  have h := hc μ (A.toNNReal • π.toFiniteMeasure) _ hl
  rwa [smul_smul,he,Real.coe_toNNReal _ hn] at h

theorem Flow.start (h : Flow ρ f) (heat : MeanHeat ρ f) (ot : OrderTests ρ f)
    {t : Query} {R H C A m : ℝ} {ε : ℝ≥0}
    (hr : 8 ≤ R) (hH : 32 ≤ H) (hA : 1 ≤ A)
    (he : (ε:ℝ)*(stretch H*C) ≤ m) (hep : (ε:ℝ)*heatKernel 2 0 ≤ 1/(8*A))
    (hc : ConvexTest ρ f t R ε)
    (hl : ∀ μ, avg H μ ≤ C → 2*m ≤ lap ρ f t.v (t.big R) μ)
    (hu : HighTest ρ f t A m)
    (x : Located (region R 0)) (ok : permitted H C x.p) :
    ∃ u, StartBounds ρ f t.v (t.small R) (t.shell R) (penalty ε) x.p u A m := by
  obtain ⟨hb,hz,hz'⟩ := ok
  obtain ⟨π,hπ,heq⟩ := normalized_start x hz
  obtain ⟨hi,h2⟩ := second_moment hπ
  have hh := h.low heat t hr hH he hb (hl _ hb)
  refine ⟨x.p.1 + A.toNNReal • π.toFiniteMeasure,
    h.penalty_assoc ot (lt_of_lt_of_le zero_lt_one t.hv) x.ord hep,hh,?_,?_⟩
  · exact (h.high t hr ε _ _).trans ((hu π hi h2).trans
      (div_le_div_of_nonneg_right hh (by norm_num)))
  · have hch := initial_chord (μ:=x.p.1) (π:=π) hc hA hz hz'
    rw [← heq] at hch
    exact hch

end DotIntegrals.Localized
end

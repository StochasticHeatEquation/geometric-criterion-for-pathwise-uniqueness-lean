import Unified.Local16.HeatStop
import Unified.Local16.Drift

/-! The compensation difference is a Bochner integral, even if u starts
from a singular finite measure. The vector majorant uses the scalar drift
against the constant one and the actual causal Conv.atom bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv

def heatDrift (c : Control a) (T : ℝ≥0) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) : Space :=
  ∫ s in Ioc 0 t, ∫ y, c.spatial u (fun _ => 1) ω s y • atom T s y ∂volume ∂timeMeasure

def markBias (c : Control a) (l : ℝ) (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) (p : Point) : Space :=
  c.field l u (ω,p) • marked (heatInput T c.γ u) (ω,p)

omit m in
theorem markBias_eq (c : Control a) (l : ℝ) (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) (p : Point) :
    c.markBias l T u ω p = c.correction l u (fun _ => 1) ω p • atom T p.1 p.2.1 := by
  simp only [markBias,marked,heatInput,Conv.integrand,correction,markField,one_mul,smul_smul]
  congr 1
  ring

private theorem mul_atom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure Point} {f : Point → ℝ} (hi : Integrable f ν)
    {H : ℝ≥0 → ℝ → E} (h : Measurable (Function.uncurry H))
    (hb : ∃ B : ℝ, ∀ s y, ‖H s y‖ ≤ B) :
    Integrable (fun p => f p • H p.1 p.2.1) ν := by
  obtain ⟨B,hB⟩ := hb
  have hm : Measurable (fun p : Point => H p.1 p.2.1) :=
    h.comp (measurable_fst.prodMk measurable_snd.fst)
  exact hi.smul_bdd B hm.aestronglyMeasurable (ae_of_all _ fun p => hB p.1 p.2.1)

theorem markBias_integrable (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (T t : ℝ≥0) (ω : Ω) : IntegrableOn (c.markBias l T u ω) (before t) (intensity a) := by
  have hi := c.correction_integrable hl hu (measurable_const (a := (1:ℝ)))
    (B := 1) (fun _ => by simp) ω t
  rw [funext (c.markBias_eq l T u ω)]
  exact mul_atom hi (measurable_atom T) (atom_bdd T)

omit m in
theorem markBias_marks (c : Control a) (hl : 0 < l) (T : ℝ≥0) (u : Paths.Field Ω)
    (ω : Ω) (s : ℝ≥0) (y : ℝ) :
    (∫ z, c.markBias l T u ω (s,y,z) ∂marks a) =
      c.spatial u (fun _ => 1) ω s y • atom T s y := by
  simp_rw [c.markBias_eq l T u ω]
  rw [integral_smul_const]
  exact congrArg (fun r : ℝ => r • atom T s y)
    (drift_mark a hl c.δ c.N c.γ (c.A y) 1 (NNReal.coe_nonneg (u s ω y))).2

theorem heatDrift_formula (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (T t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s => ∫ y, c.spatial u (fun _ => 1) ω s y • atom T s y)
      (Ioc 0 t) timeMeasure ∧
    (∫ p in before t, c.markBias l T u ω p ∂intensity a) = c.heatDrift T u t ω := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hi := c.markBias_integrable hl hu T t ω
  rw [IntegrableOn,before_intensity] at hi
  have he : (fun s => ∫ p, c.markBias l T u ω (s,p) ∂volume.prod (marks a)) =ᵐ[timeMeasure.restrict (Ioc 0 t)]
      fun s => ∫ y, c.spatial u (fun _ => 1) ω s y • atom T s y := by
    filter_upwards [hi.prod_right_ae] with s hs
    rw [integral_prod _ hs]
    exact integral_congr_ae (ae_of_all _ (c.markBias_marks hl T u ω s))
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [before_intensity,integral_prod _ hi]
  exact integral_congr_ae he

end Unified.Local16.Control

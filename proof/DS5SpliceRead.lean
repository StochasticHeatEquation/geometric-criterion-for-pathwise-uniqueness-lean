import DS5SpliceLaw
import DS5FirstSupport
import DS5DensityBridge

/-! One and the same raw first-point move supplies the actual
    stable-channel edit identity and bounded completed tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable DS5.Config
open scoped NNReal ENNReal Classical
namespace DS5.Trace
set_option maxHeartbeats 1500000
variable {a : Index} {S : Set Input} {T : S → S} {W : Window a}
    {C : Set Input} {w : Input → ℝ} {L : ℝ≥0}

theorem splice_read (full : ∀ᵐ x ∂law a, x ∈ S) (mt : Measurable T)
    (causalT : ∀ t, Measurable[On S (rawCounts t),On S (rawCounts t)] T)
    (edit : Edit W (extend T) C w) (test : RawCut a T C L)
    {E : Set (Sample a)} (me : MeasurableSet E) (inside : E ⊆ N a ⁻¹' C)
    {B h : ℝ} (sz : ∀ p ∈ W.carrier, p.2.2 ≤ B * h ^ (3/(2*a.val))) :
    let θ := lift a (extend T)
    Measurable θ ∧ (∀ t, Measurable[F a t,F a t] θ) ∧
    Grid.TestDensity (probLaw a) E θ L ∧
    ∀ᵐ x ∂(probLaw a).restrict E, ∃ p p' : Point,
      p.2.2 ≤ B * h ^ (3/(2*a.val)) ∧ p'.2.2 ≤ B * h ^ (3/(2*a.val)) ∧
      (driver a).N (θ x) + Measure.dirac p = (driver a).N x + Measure.dirac p' := by
  have ht := trace_of_cut full mt causalT edit test
  refine ⟨meas ht,causal ht,Grid.tests_of_image (meas ht) (completed_cut ht test inside),?_⟩
  exact Grid.first_support (replace_lift edit)
    ((ae_restrict_mem me).mono fun _ hx => inside hx) sz

#print axioms splice_read
end DS5.Trace

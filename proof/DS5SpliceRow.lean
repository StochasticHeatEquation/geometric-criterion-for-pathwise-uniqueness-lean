import DS5SpliceRead
import DS5FirstWeight

/-! Apply the same original marked edit to a positive detection trial.
Only the equality of the two pre-edit signed weights is exposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable DS5.Config
open scoped NNReal ENNReal Classical
namespace DS5.Trace
set_option maxHeartbeats 1500000
variable {a : Index} {S : Set Input} {T : S → S} {W : Window a}
    {C : Set Input} {w : Input → ℝ} {L : ℝ≥0}

open SHEUnified.PairFive.Repair (Trial)
variable {q H b K A h B : ℝ} {p n : Trial (probLaw a) (F a) q H b K A h}

theorem splice_row (full : ∀ᵐ x ∂law a, x ∈ S) (mt : Measurable T)
    (causalT : ∀ t, Measurable[On S (rawCounts t),On S (rawCounts t)] T)
    (edit : Edit W (extend T) C w) (test : RawCut a T C L)
    (inside : p.cut ⊆ N a ⁻¹' C)
    (early : ∀ y ∈ W.carrier, p.t-h.toNNReal < y.1)
    (sz : ∀ y ∈ W.carrier, y.2.2 ≤ B * h ^ (3/(2*a.val)))
    (both : n.w =ᵐ[probLaw a] p.w) :
    let θ := lift a (extend T)
    (Grid.TestDensity (probLaw a) p.cut θ L ∧ n.w =ᵐ[probLaw a] p.w ∧
      (∀ᵐ x ∂(probLaw a).restrict p.cut, p.w (θ x) = p.w x)) ∧
    (∀ᵐ x ∂(probLaw a).restrict p.cut, ∃ y y' : Point,
        y.2.2 ≤ B * h ^ (3/(2*a.val)) ∧ y'.2.2 ≤ B * h ^ (3/(2*a.val)) ∧
        (driver a).N (θ x) + Measure.dirac y = (driver a).N x + Measure.dirac y') := by
  have me := (F a).le p.t _ p.mc
  have l := splice_read full mt causalT edit test me inside sz
  have ht := trace_of_cut full mt causalT edit test
  refine ⟨⟨l.2.2.1,both,?_⟩,l.2.2.2⟩
  exact Grid.first_weight (p:=p) (canonical a) (qmp ht) (replace_lift edit)
    ((ae_restrict_mem me).mono fun _ hx => inside hx) early

#print axioms splice_row
end DS5.Trace

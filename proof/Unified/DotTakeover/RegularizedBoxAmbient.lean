import Unified.DotTakeover.RegularizedBoxActual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.RegularizedBox
open Strong (Fixed)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open ClosedWindow (terminal WhiteTerminalLimit MarkedTerminalLimit)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

/-- Same lower bound on any original actual Gaussian regularized path, in
the manuscript's physically zoomed K_L event (not only the canonical law). -/
theorem white_box_return_ambient {γ b r L ε : ℝ}
    (ha : RootAux.Admissible 2 γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hL : 0 < L) (hε : 0 < ε)
    (power : WhitePowerEntry γ b (SHEClosed.Joint.scaling 2 γ) L ε r)
    (limit : WhiteTerminalLimit γ (1-b).toNNReal) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ ξ0 : ℝ, 0 < ξ0 ∧ ∀ f : Fixed 2, f.ξ ≤ ξ0 →
      ∀ μ ∈ box L, ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {W : WhiteNoise P F} {X : Paths.Process Ω} {u : Paths.Field Ω},
        WhitePath W f.scheme γ μ X u →
        4*b^r ≤ P.real {w | Unified.Local17.Physical.focus b k 0 (X (1-b).toNNReal w) ∈ box L} := by
  intro k
  obtain ⟨ξ0,hξ0,h⟩ := white_uniform_regularized_box_return ha hb hr hL hε power limit
  refine ⟨ξ0,hξ0,?_⟩
  intro f hf μ hμ Ω m P inst F fc fr W X u sol
  obtain ⟨Qf,hQf,huQf,_,_⟩ := Strong.white_graph_family f ha
  have hi := h f hf μ hμ (Qf μ) (hQf μ)
  have he := ENNReal.toReal_mono (measure_ne_top _ _) hi
  rw [ENNReal.toReal_ofReal (by have h := hb.1; positivity),← measureReal_def,
    ClosedWindow.white_any_ambient ha huQf sol (1-b).toNNReal,
    physical_event sol.data.adapted (1-b).toNNReal (boxAt_closed hb.1 k L).measurableSet] at he
  simpa only [box_zoom b k L hb.1] using he

/-- Same lower bound on any original actual Gaussian regularized path, in
the manuscript's physically zoomed K_L event (not only the canonical law). -/
theorem marked_box_return_ambient (δ : Stable.Index) {γ b r L ε : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hL : 0 < L) (hε : 0 < ε)
    (power : MarkedPowerEntry δ γ b (SHEClosed.Joint.scaling δ.val γ) L ε r)
    (limit : MarkedTerminalLimit δ γ (1-b).toNNReal) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ ξ0 R0 : ℝ, 0 < ξ0 ∧ 0 < R0 ∧ ∀ f : Fixed δ.val, f.ξ ≤ ξ0 → Icc (-R0) R0 ⊆ f.A →
      ∀ μ ∈ box L, ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {J : Stable.MarkedPRM δ P F} {X : Paths.Process Ω} {u : Paths.Field Ω},
        MarkedPath J f.scheme γ μ X u →
        4*b^r ≤ P.real {w | Unified.Local17.Physical.focus b k 0 (X (1-b).toNNReal w) ∈ box L} := by
  intro k
  obtain ⟨ξ0,R0,hξ0,hR0,h⟩ := marked_uniform_regularized_box_return δ ha hb hr hL hε power limit
  refine ⟨ξ0,R0,hξ0,hR0,?_⟩
  intro f hf hInt μ hμ Ω m P inst F fc fr J X u sol
  obtain ⟨Qf,hQf,huQf,_,_⟩ := Strong.marked_graph_family δ f ha
  have hi := h f hf hInt μ hμ (Qf μ) (hQf μ)
  have he := ENNReal.toReal_mono (measure_ne_top _ _) hi
  rw [ENNReal.toReal_ofReal (by have h := hb.1; positivity),← measureReal_def,
    ClosedWindow.marked_any_ambient ha huQf sol (1-b).toNNReal,
    physical_event sol.data.adapted (1-b).toNNReal (boxAt_closed hb.1 k L).measurableSet] at he
  simpa only [box_zoom b k L hb.1] using he

end Unified.DotTakeover.RegularizedBox
#print axioms Unified.DotTakeover.RegularizedBox.white_box_return_ambient
#print axioms Unified.DotTakeover.RegularizedBox.marked_box_return_ambient

import DS5Natural

/-! Full configuration-level statement for the fixed-start regularized map.
    The driver array uses all rational compensated rectangle integrals and
    the positive rational mark intervals on the same Poisson configuration. -/
noncomputable section
open MeasureTheory Set Filter Unified Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Edited
open Group17.StableArray (Data)
open scoped NNReal ENNReal
namespace DS5.Config
set_option maxHeartbeats 2600000

variable {a : Index} {T : Input → Input} {C : Set Input} {w : Input → ℝ}
  {ξ γ : ℝ} {A : Set ℝ} {W : Window a}

def Edit (W : Window a) (T : Input → Input) (C : Set Input) (w : Input → ℝ) : Prop :=
  ∀ᵐ ν ∂law a, let p := First.selector ν W.carrier;
    (ν ∉ C → T ν = ν) ∧ (ν ∈ C → ν W.carrier ≠ 0 ∧ p.2.2 < w ν ∧
      (p.1,p.2.1,w ν) ∈ W.carrier ∧ T ν = First.replace ν p (p.1,p.2.1,w ν))

theorem replace_lift (he : Edit W T C w) :
    First.Replaces (driver a) W (lift a T) (N a ⁻¹' C) (w ∘ N a) := he

theorem order_time (W : Window a) :
    IsStoppingTime (F a) (fun ω => First.whenFirst (N a ω) W.carrier) ∧
    ∀ᵐ ω ∂probLaw a, let ν := N a ω;
      (ν W.carrier = 0 → First.whenFirst ν W.carrier = ⊤) ∧
      (ν W.carrier ≠ 0 → let p := First.selector ν W.carrier;
        First.whenFirst ν W.carrier = p.1 ∧ p ∈ W.carrier ∧ 0 < p.1 ∧
        0 < p.2.2 ∧ ν {p} = 1 ∧ ∀ q, First.IsFirst ν W.carrier q → q = p) := by
  classical
  refine ⟨First.stopping (driver a) W,?_⟩
  filter_upwards [First.samples (driver a) W] with ω h
  refine ⟨fun hz => ?_,fun hn => ⟨?_,First.facts h hn⟩⟩
  · exact if_pos hz
  · exact if_neg hn

abbrev MapPath := FiniteMeasure ℝ → Data .all → ℝ≥0 → FiniteMeasure ℝ

def EditedEquation (W : Window a) (T : Input → Input) (C : Set Input) (w : Input → ℝ)
    (A : Set ℝ) (ξ γ : ℝ) (g : FiniteMeasure ℝ) (U : MapPath)
    (u : Paths.Field (Sample a)) : Prop :=
  let V := fun t ω => U g (record a (lift a T ω)) t
  let v := fun t ω => u t (lift a T ω)
  let S := First.source (driver a) W (lift a T) A ξ γ u
  Paths.WeakData (probLaw a) (F a) a.val g V v ∧
  (∀ B, MeasurableSet B → Measurable (fun ω => S ω B)) ∧
  (∀ ω, IsFiniteMeasure (S ω)) ∧
  (∀ᵐ ω ∂probLaw a, let ν := N a ω;
    let p := First.selector ν W.carrier
    (ν ∉ C → S ω = 0) ∧ (ν ∈ C →
      S ω = ENNReal.ofReal ((w ν - p.2.2) *
        coeff A ξ γ p.2.1 (u p.1 ω p.2.1)) • Measure.dirac (p.1,p.2.1))) ∧
  ∀ f, Gaussian.IsTest f → ∃ J, Compensated (driver a) (test A ξ γ v f) J ∧
    Shift.Dynamics (probLaw a) (fun _ => g) V f (fun t ω => J t ω + First.readSource S f t ω)

theorem edited_mark_source (g : FiniteMeasure ℝ) (U : MapPath)
    (u : Paths.Field (Sample a)) (hξ : 0 < ξ) (ha : OrdConnected A)
    (hb : Bornology.IsBounded A)
    (strong : MarkedPath (driver a)
      (.regularized ξ hξ A ha (fun _ => hb) (fun h => False.elim (a.property.2.ne h))) γ g
      (fun t ω => U g (record a ω) t) u)
    (hT : Measurable T) (causal : ∀ t, Measurable[rawCounts t,rawCounts t] T)
    (he : Edit W T C w) (ac : (law a).map T ≪ law a) :
    EditedEquation W T C w A ξ γ g U u := by
  exact First.actual (canonical a) (lift_meas hT ac) (lift_ac hT ac)
    (lift_causal a causal) (replace_lift he) hξ ha _ _ strong

#print axioms order_time
#print axioms edited_mark_source
end DS5.Config

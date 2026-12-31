import Unified.Local16.TerminalSplit

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

variable {η γ δ K N : ℝ} {n : ℕ}


def AdmissibleCut (a : Index) (δ N γ K l : ℝ) : Prop :=
  0 < l ∧ ∀ A u z : ℝ, |A| ≤ K → 0 ≤ u → |tilt a δ N γ l A u z| ≤ 1/2

theorem change_at (c : Control a) (h : LocalSolution D c.γ μ X u)
    (hc : AdmissibleCut a c.δ c.N c.γ c.K l) :
    ∃ I Z Q, JumpTilt c D μ X u l I Z Q := by
  have hl : 0 < l ∧ ∀ p, |c.field l u p| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 + c.field l u p ∧
      1 + c.field l u p ≤ 3 / 2 := by
    refine ⟨hc.1,fun p => ?_⟩
    have hv : |c.field l u p| ≤ 1 / 2 := hc.2 _ _ _ (c.bounded _) (NNReal.coe_nonneg _)
    exact ⟨hv,factor_bounds hv⟩
  have hu := h.paths.predictable
  have hb := fun p => (hl.2 p).1
  let Q := c.law D hl.1 hu hb
  refine ⟨c.logIntegral D hl.1 hu hb,c.likelihood D hl.1 hu hb,Q,hl.1,hl.2,
    c.predictable l hu,?_,c.logIntegral_spec D hl.1 hu hb,c.likelihood_eq D hl.1 hu hb,
    c.likelihood_pos D hl.1 hu hb,c.likelihood_martingale D hl.1 hu hb,
    fun _ => rfl,c.law_probability D hl.1 hu hb,fun t _ => c.law_ae D hl.1 hu hb t,
    fun _ _ hst _ => c.law_consistent D hl.1 hu hb hst,?_,?_,
    fun t _ => c.transfer_half D hl.1 hu hb t,fun t _ => c.weak_tilt D hl.1 hu hb h t⟩
  · intro ω t
    have hs := c.section_rate hl.1 hu ω t
    exact ⟨hs.1,hs.2,square_rate_eq a hl.1 c.δ c.N c.γ c.A (fun y => (u t ω y : ℝ)) hs.1⟩
  · intro t E hE
    exact ⟨c.law_initial D hl.1 hu hb t hE,c.likelihood_initial D hl.1 hu hb t hE,
      c.likelihood_second_initial D hl.1 hu hb t hE⟩
  · intro t f hf
    have hac : Q t ≪ P := withDensity_absolutelyContinuous _ _
    have hp : MarkedPredictable F (fun z => 1 + c.field l u z) :=
      measurable_const.add (c.predictable l hu)
    exact (bias_lift D hac hp t (fun _ => c.tilted_compensator D hl.1 hu hb t) hf).2

end Unified.Local16.Control

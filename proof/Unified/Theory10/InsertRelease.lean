import Unified.Theory10.InsertLocal

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}
variable {H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {b d : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ}

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

/-- At each upper cap use common lower cutoffs on the two domains.
The bounded-source inequalities are needed only for the readings
before addition of any atoms inserted at S. -/
def LocalInserts (T S : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ h h' : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
    ∃ b d : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ,
    (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧ FieldLimit F P T h (H i) ∧
    FieldLimit F P T h' (H' i) ∧ Matched P F S I h b ∧ Matched P F S I h' d ∧
    ∀ k : ℕ, V.RawOrder D W S U ε (i+1 : ℝ) c (b k) (d k)
      (priorStart S (V.test W S) ξ (I.limit k)) (priorStart S (heatTest S) ξ (I.limit k))

include hu hb hc in
theorem release_bands (hS : S ≤ T)
    (hs : ∀ᵐ ω ∂P, ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ V.V)
    (ho : V.LocalInserts D W T S U c H H' ξ I) :
    V.BandData D W T S U c H H' (insertStart S (V.test W S) ξ I)
      (insertStart S (heatTest S) ξ I) := by
  intro i
  obtain ⟨ε,h,h',b,d,hp,he,hh,hf,hl,hl',hr⟩ := ho i
  exact ⟨ε,h,h',hp,he,hh,hf,V.order_release D hu hb hc W hS hh hf hl hl' hp hs hr⟩

include hc in
theorem release_inserted (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hf : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H' i)
      (beforeInput I (startFlow ξ) impulseFlow))
    (hs : ∀ᵐ ω ∂P, ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ V.V)
    (ho : V.LocalInserts D W T S U c H H' ξ I) :
    ∃ N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D S U c H' N (heatTest S) (insertStart S (heatTest S) ξ I) ∧
      Realized D hu hb freeHeat T S c H' N (beforeInput I (startFlow ξ) impulseFlow)
        (heatTest S) (insertStart S (heatTest S) ξ I) ∧
      V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
        (beforeInput I (V.initial W ξ) (V.impulse W)) (insertStart S (V.test W S) ξ I) :=
  V.both_inserted D hu hb hc W bm hS hξ hx hf (V.release_bands D hu hb hc W hS hs ho)

end Window
end Unified.Theory10

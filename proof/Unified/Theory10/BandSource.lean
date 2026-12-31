import Unified.Theory10.BandRing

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
variable {H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {Z' : (ℝ → ℝ) → Ω → ℝ}
namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

variable {N : ℕ → Ω → FiniteMeasure ℝ}

/-- Different integer upper caps may use different positive cutoff sequences.
Only the two domains at the same cap need a common sequence. -/
def BandData (T S : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (Z Z' : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ h h' : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
    (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ FieldLimit F P T h (H i) ∧
    FieldLimit F P T h' (H' i) ∧ V.RawOrder D W S U ε (i+1 : ℝ) c h h' Z Z'

include hu hb hc in
theorem all_ring_orders (hS : S ≤ T)
    (hν : CapFormulas D S U c H' N (heatTest S) Z')
    (ho : V.BandData D W T S U c H H' Z Z') (i : ℕ) :
    RingOrder D S U (i+1 : ℝ) c (H i) (V.test W S) Z (N i) := by
  obtain ⟨ε,h,h',hp,he,hk,hf,hr⟩ := ho i
  refine V.ring_from_fields D hu hb (by positivity : 0 < (i:ℝ)+1) hc W hS hk hf hp he ?_ hr
  rintro φ ⟨hm,B,hB⟩
  exact hν φ hm B hB i

include hc in
theorem density_from_bands (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q))
    (hν : CapFormulas D S U c H' N (heatTest S) (densityStart S (heatTest S) ξ q))
    (ho : V.BandData D W T S U c H H' (densityStart S (V.test W S) ξ q)
      (densityStart S (heatTest S) ξ q)) :
    V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
      (V.initial W ξ + V.source W q) (densityStart S (V.test W S) ξ q) :=
  V.recover_density D hu hb hc W bm hS hξ hq hx (V.all_ring_orders D hu hb hc W hS hν ho)

include hc in
theorem inserted_from_bands (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hx : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W)))
    (hν : CapFormulas D S U c H' N (heatTest S) (insertStart S (heatTest S) ξ I))
    (ho : V.BandData D W T S U c H H' (insertStart S (V.test W S) ξ I)
      (insertStart S (heatTest S) ξ I)) :
    V.Recovered D hu hb W (V.pathDensity W bm).heat T S c H N
      (beforeInput I (V.initial W ξ) (V.impulse W)) (insertStart S (V.test W S) ξ I) :=
  V.recover_inserted D hu hb hc W bm hS hξ hx (V.all_ring_orders D hu hb hc W hS hν ho)

end Window

def priorStart (S : ℝ≥0) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) (φ : ℝ → ℝ) (ω : Ω) :=
  startRead ξ (K φ) ω + ∑ i, if I.time i ω < (S : WithTop ℝ≥0) then
    impulseTest (K φ) (I.time i ω) (I.mass i ω) else 0

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Same noise, including the terminal jump, on both sides. The mass
inserted at S is added after evaluating the noise on the predictable field. -/
theorem raw_insert (δ M : ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (φ : ℝ → ℝ) (ω : Ω)
    (h : ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      massRead (K φ) S (I.mass i ω) = ∫ x, φ x ∂(I.mass i ω).toMeasure) :
    rawRead D S U δ M (K φ) c u (insertStart S K ξ I φ) ω =
      rawRead D S U δ M (K φ) c u (priorStart S K ξ I φ) ω +
        ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ x, φ x ∂(I.mass i ω).toMeasure else 0 := by
  have he : (∑ i, if I.time i ω = (S : WithTop ℝ≥0) then
      impulseTest (K φ) S (I.mass i ω) else 0) =
      ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then ∫ x, φ x ∂(I.mass i ω).toMeasure else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : I.time i ω = (S : WithTop ℝ≥0)
    · rw [ite_eq_left hi,ite_eq_left hi]
      have ht : (S : WithTop ℝ≥0).untopA = S :=
        WithTop.untopA_eq_untop (show (S : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
      exact (congrArg (fun t => massRead (K φ) t (I.mass i ω)) ht).trans (h i hi)
    rw [ite_eq_right hi,ite_eq_right hi]
  simp only [rawRead,insertStart,Pi.add_apply,priorStart,impulse_split,he]
  ring

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- When both domains receive the same direct insertions at S, it
suffices to compare their readings after noise and before those insertions. -/
theorem order_insert (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n)
    (hs : ∀ᵐ ω ∂P, ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ V.V)
    (ho : V.RawOrder D W S U ε M c H H' (priorStart S (V.test W S) ξ I)
      (priorStart S (heatTest S) ξ I)) :
    V.RawOrder D W S U ε M c H H' (insertStart S (V.test W S) ξ I)
      (insertStart S (heatTest S) ξ I) := by
  intro s hset j hj
  filter_upwards [hs,ho s hset j hj] with ω hw he
  have hp : 0 ≤ ∑ i, if I.time i ω = (S : WithTop ℝ≥0) then
        ∫ x, oneSet s x ∂(I.mass i ω).toMeasure else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split
    · apply integral_nonneg
      intro x
      by_cases hx : x ∈ s <;> simp [oneSet,hx]
    exact le_rfl
  rw [raw_insert D (ε j) M (V.test W S) ξ I (oneSet s) ω
        (fun i hi => V.zero_lag W S _ _ (hw i hi)),
      raw_insert D (ε j) M (heatTest S) ξ I (oneSet s) ω (fun _ _ => massRead_now _ _ _)]
  exact ⟨add_nonneg he.1 hp,add_le_add he.2 le_rfl⟩

end Window
end Unified.Theory10

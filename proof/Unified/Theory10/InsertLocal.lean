import Unified.Theory10.InsertRaw
import Unified.Theory10.BothBands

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

/-- The first argument of b is the mass budget. The second is the lower
mark cutoff index. The matching of the fields is the local uniqueness
input, only in the time-space measure and only up to the source stop. -/
structure Matched (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : ℝ≥0) {n : ℕ}
    (I : Inserts F n) (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ)
    (b : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  pred : ∀ k j, PredictableField F (b k j)
  sq : ∀ k j, Square P S univ (b k j)
  eq : ∀ k j : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ, (p.1 : WithTop ℝ≥0) ≤ I.hit k ω →
    b k j p.1 ω p.2 = H j p.1 ω p.2

include hu hb hc in
theorem matched_read (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hl : Matched P F S I H b) {j : ℕ} (hp : 0 < ε j) (hd : ε j ≤ M)
    (hk : RegularKernel K) (ht : BTest φ) (ξ : Ω → FiniteMeasure ℝ) (k : ℕ) :
    ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < I.hit k ω →
      rawRead D S U (ε j) M (K φ) c (b k j) (insertStart S K ξ (I.limit k) φ) ω =
      rawRead D S U (ε j) M (K φ) c (H j) (insertStart S K ξ I φ) ω := by
  obtain ⟨hf,B,hB⟩ := ht
  filter_upwards [raw_until D hu hb hc hp hd (hl.pred k j) (hh.pred j) (hl.sq k j)
    ((hh.sq j).mono fun _ hw => hw.mono_measure (box_mono hS _)) (I.stop_hit k)
    (hl.eq k j) (hk.meas hf) (hk.bound hB) (insertStart S K ξ I φ)] with ω hw h
  refine Eq.trans ?_ (hw h.le)
  simp only [rawRead,insertStart,Pi.add_apply,I.read_before _ h]

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]

include hu hb hc in
/-- Release the source localization on both domains. The local order is
needed before the simultaneous direct term, on the bounded input only. -/
theorem order_release (hS : S ≤ T) (hh : FieldLimit F P T H u) (hh' : FieldLimit F P T H' v)
    (hl : Matched P F S I H b) (hl' : Matched P F S I H' d) (hp : ∀ j, 0 < ε j)
    (hs : ∀ᵐ ω ∂P, ∀ i, I.time i ω = (S : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ V.V)
    (ho : ∀ k : ℕ, V.RawOrder D W S U ε M c (b k) (d k)
      (priorStart S (V.test W S) ξ (I.limit k)) (priorStart S (heatTest S) ξ (I.limit k))) :
    V.RawOrder D W S U ε M c H H' (insertStart S (V.test W S) ξ I)
      (insertStart S (heatTest S) ξ I) := by
  intro s hset j hj
  have ht := one_test (ring_meas hset)
  have hq (k : ℕ) := V.order_insert D W ξ (I.limit k)
    (hs.mono fun _ h i hi => I.limit_support k (h i hi)) (ho k) s hset j hj
  filter_upwards [ae_all_iff.mpr hq,
    ae_all_iff.mpr (matched_read D hu hb hc hS hh hl (hp j) hj (V.regular W S) ht ξ),
    ae_all_iff.mpr (matched_read D hu hb hc hS hh' hl' (hp j) hj (regular_heat S) ht ξ)]
    with ω h1 h2 h3
  obtain ⟨k,hk⟩ := (I.eventually_same ω).exists
  have h : (S : WithTop ℝ≥0) < I.hit k ω := by rw [hk.2]; exact WithTop.coe_lt_top _
  rw [← h2 k h,← h3 k h]
  exact h1 k

end Window
end Unified.Theory10

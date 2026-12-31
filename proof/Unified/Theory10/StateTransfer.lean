import Unified.Theory10.StateOrder
import Unified.Theory10.Realized

open MeasureTheory ProbabilityTheory Set Filter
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
open Classical
variable {X' : ℕ → Ω → FiniteMeasure ℝ} {H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Each cap and each nonnegative bounded test can have its own null set. -/
theorem transfer_tests (h : ∀ i (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
    (∀ x, ‖φ x‖ ≤ 1) → ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
      evaluate (X i) φ ω ≤ evaluate (X' i) φ ω) :
    ∀ᵐ ω ∂P, (stateAt (capTime D hu hb) S X ω).toMeasure ≤
      (stateAt (capTime D hu hb) S X' ω).toMeasure := by
  apply ae_measure_order
  intro d
  have ht := ae_all_iff.mpr (fun i => h i (setTest d) (setTest_meas d)
    (fun x => (setTest_bounds d x).1) (fun x => (setTest_bounds d x).2))
  filter_upwards [least_cap D hu hb S,ht] with ω hn hw
  exact hw (Nat.find (usable_exists (capTime D hu hb) S ω)) hn.1

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
/-- Only the predictable time interval of each cap is needed, including its endpoint. -/
theorem stopped_order (σ : ℕ → Ω → WithTop ℝ≥0)
    (h : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ σ i ω →
      0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ patch σ H p.1 ω p.2 ∧
      patch σ H p.1 ω p.2 ≤ patch σ H' p.1 ω p.2 := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  filter_upwards [ae_all_iff.mpr hw] with p hp
  simp only [patch,stopField]
  split
  · next ht => exact hp _ ht.2
  exact ⟨le_rfl,le_rfl⟩

/-- Positivity for states is intrinsic to finite measures. -/
theorem positive_read (μ : FiniteMeasure ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ pair μ φ := integral_nonneg hφ

def Ordered (P : Measure Ω) (T : ℝ≥0) (Y Y' : Ω → FiniteMeasure ℝ)
    (u v : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (Y' ω).toMeasure ∧
    ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2 ∧ u p.1 ω p.2 ≤ v p.1 ω p.2

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem patch_order
    (hs : ∀ i, ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
      (X i ω).toMeasure ≤ (X' i ω).toMeasure)
    (hf : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb i ω →
      0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2) :
    let σ := capTime D hu hb
    Ordered P T (stateAt σ S X) (stateAt σ S X') (patch σ H) (patch σ H') := by
  intro σ
  apply Filter.Eventually.and _ (stopped_order σ hf)
  filter_upwards [least_cap D hu hb S,ae_all_iff.mpr hs] with ω hn hw
  exact hw (Nat.find (usable_exists σ S ω)) hn.1

variable {A' : Heat} {G' : Ω → ℝ × ℝ → ℝ}
    {K' : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z' : (ℝ → ℝ) → Ω → ℝ} {Y' : Ω → FiniteMeasure ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- In particular one may compare any full killed solution with any full
free solution, using their respective cap families on the same driver. -/
theorem full_order (ha : Realized D hu hb A T S c H X G K Z)
    (hb' : Realized D hu hb A' T S c H' X' G' K' Z')
    (hs : ∀ i (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, ‖φ x‖ ≤ 1) →
      ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
        evaluate (X i) φ ω ≤ evaluate (X' i) φ ω)
    (hf : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb i ω →
      0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2)
    (hu' : Full D A T U c u G) (hy : FullFormulas D S U c u Y K Z)
    (hv : Full D A' T U c v G') (hy' : FullFormulas D S U c v Y' K' Z') :
    Ordered P T Y Y' u v := by
  filter_upwards [ha.2.2.2 u Y hu' hy, hb'.2.2.2 v Y' hv hy',
    transfer_tests D hu hb hs, stopped_order (capTime D hu hb) hf] with ω h1 h2 h3 h4
  refine ⟨by rw [← h1.1,← h2.1]; exact h3,?_⟩
  filter_upwards [h1.2,h2.2,h4] with p e1 e2 ho
  rw [← e1,← e2]
  exact ho

end Unified.Theory10

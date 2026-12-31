import Unified.Theory10.StateReadings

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
open Unified.Resolve

/-- For a fixed deterministic time S, select a single actual finite measure.
No exceptional set in the measure equalities depends on a Borel set. -/
def AtTime (A : Heat) (T S : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℕ → Ω → FiniteMeasure ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  let σ := capTime D hu hb
  let Y := stateAt σ S X
  (∀ i, Measurable[F S] (X i)) ∧ Measurable[F S] Y ∧
  (∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < σ i ω → Y ω = X i ω) ∧
  (∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < σ i ω → ∀ j ≥ i, X i ω = X j ω) ∧
  (∀ᵐ ω ∂P, ∀ᶠ i in atTop, X i ω = Y ω) ∧
  FullFormulas D S U c (patch σ H) Y K Z ∧
  ∀ w Y', Full D A T U c w G → FullFormulas D S U c w Y' K Z → Y =ᵐ[P] Y'

omit [F.IsRightContinuous] in
theorem measure_lift (hr : AllReadings D hu hb A T S c H G K Z)
    (hx : CapFormulas D S U c H X K Z) :
    AtTime D hu hb A T S c H X G K Z := by
  let σ := capTime D hu hb
  let Y := stateAt σ S X
  have ap (j : ProbeIndex) := read_measure D hu hb A hr hx
    (probe j).continuous.measurable (probe j).norm_coe_le_norm
  have hm (i : ℕ) : Measurable[F S] (X i) :=
    state_measurable fun j => (ap j).1 i
  have he : ∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < σ i ω → Y ω = X i ω :=
    probe_overlap fun j => (ap j).2.1
  refine ⟨hm,stateAt_meas D hu hb hm,he,overlap_all D hu hb he,?_,?_,?_⟩
  · filter_upwards [he,cover_time D hu hb S] with ω h1 h2
    exact h2.mono fun i hi => (h1 i hi).symm
  · exact fun _ hf _ hb' => (read_measure D hu hb A hr hx hf hb').2.2.1
  intro w Y' hw hy
  apply probe_agreement
  intro j
  obtain ⟨J,hJ⟩ := hy (probe j) (probe j).continuous.measurable _ (probe j).norm_coe_le_norm
  exact (ap j).2.2.2 w J _ hw hJ

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem measure_cap_eq (h : AtTime D hu hb A T S c H X G K Z) (i : ℕ)
    (hi : 0 < (i:ℝ)+1) :
    stateAt (capTime D hu hb) S X =ᵐ[capMeasure D (upperBand a S hu hb hi)] X i := by
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a S hu hb hi))
  filter_upwards [hac.ae_le h.2.2.1,hac.ae_le (before_first D hu hb hi S),
    cap_absent D hu hb hi (le_refl S) le_rfl] with ω he ht hn
  exact he i (ht.mpr hn)

end Unified.Theory10

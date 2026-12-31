import Unified.Theory10.MeasureCode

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

/-- The cap states are given as finite measures. Their mild formulas
may have different exceptional sets for different tests. -/
def CapFormulas (S : ℝ≥0) (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℕ → Ω → FiniteMeasure ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) → ∀ i : ℕ,
    ∃ I, PairAt D U S (i+1 : ℝ) (K φ) c (H i) (Z φ) I (evaluate (X i) φ)

def FullFormulas (S : ℝ≥0) (U : Set ℝ) (c w : ℝ≥0 → Ω → ℝ → ℝ)
    (Y : Ω → FiniteMeasure ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ)
    (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
    ∃ J, FullPair D S U (K φ) c w (Z φ) J (evaluate Y φ)

def AllReadings (A : Heat) (T S : ℝ≥0)
    (c : ℝ≥0 → Ω → ℝ → ℝ) (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
    Readings D hu hb A T S (K φ) c H G (Z φ)

open Classical
omit [F.IsRightContinuous] in
/-- Scalar uniqueness is used before intersecting the integer cap events. -/
theorem read_measure (hr : AllReadings D hu hb A T S c H G K Z)
    (hx : CapFormulas D S U c H X K Z) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B) :
    let Y := stateAt (capTime D hu hb) S X
    (∀ i, Measurable[F S] (evaluate (X i) φ)) ∧
    (∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
      evaluate Y φ ω = evaluate (X i) φ ω) ∧
    (∃ J, FullPair D S U (K φ) c (patch (capTime D hu hb) H) (Z φ) J (evaluate Y φ)) ∧
    ∀ w J' Y', Full D A T U c w G → FullPair D S U (K φ) c w (Z φ) J' Y' →
      evaluate Y φ =ᵐ[P] Y' := by
  intro Y
  obtain ⟨I,R,J,U',hi,_,hj,he,_,ec,ef⟩ := hr φ hφ B hB
  have matchCap (i : ℕ) : R i =ᵐ[P] evaluate (X i) φ := by
    obtain ⟨I',hI'⟩ := hx φ hφ B hB i
    exact ec i I' _ hI'
  have eq : evaluate Y φ =ᵐ[P] U' := by
    filter_upwards [least_cap D hu hb S,ae_all_iff.mpr matchCap,he] with ω hn heq e
    let i := Nat.find (usable_exists (capTime D hu hb) S ω)
    exact (heq i).symm.trans (e i hn.1)
  refine ⟨fun i => complete_meas (P := P) (hi i).1 (matchCap i).symm,?_,
    ⟨J,hj.1,eq.trans hj.2⟩,fun w J' Y' hw hJ' => eq.trans (ef w J' Y' hw hJ')⟩
  filter_upwards [eq,ae_all_iff.mpr matchCap,he] with ω h1 h2 h3
  exact fun i h => h1.trans ((h3 i h).symm.trans (h2 i))

end Unified.Theory10

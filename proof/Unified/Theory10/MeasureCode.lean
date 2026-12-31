import Unified.Theory10.FixedFibre
import Unified.ResolveKernelBase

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

def evaluate (Y : Ω → FiniteMeasure ℝ) (φ : ℝ → ℝ) (ω : Ω) := pair (Y ω) φ

theorem probe_separates {μ ν : FiniteMeasure ℝ}
    (h : ∀ j, pair μ (probe j) = pair ν (probe j)) : μ = ν := by
  apply Decode.code_inj
  funext j
  apply Subtype.ext
  exact congrArg (fun r : ℝ => Real.exp (-r)) (h j)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem state_measurable (h : ∀ j, Measurable[F S] (evaluate Y (probe j))) :
    Measurable[F S] Y := by
  let : MeasurableSpace Ω := F S
  apply measurable_of_code
  apply measurable_pi_iff.mpr
  intro i
  exact (h i).neg.exp.subtype_mk

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem probe_agreement {Y' : Ω → FiniteMeasure ℝ}
    (h : ∀ j, evaluate Y (probe j) =ᵐ[P] evaluate Y' (probe j)) : Y =ᵐ[P] Y' := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact probe_separates hw

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem probe_overlap {σ : ℕ → Ω → WithTop ℝ≥0}
    (h : ∀ j, ∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < σ i ω →
      evaluate Y (probe j) ω = evaluate (X i) (probe j) ω) :
    ∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < σ i ω → Y ω = X i ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact fun i hi => probe_separates fun j => hw j i hi

open Classical
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem least_cap (S : ℝ≥0) :
    ∀ᵐ ω ∂P, let n := Nat.find (usable_exists (capTime D hu hb) S ω)
             (S : WithTop ℝ≥0) < capTime D hu hb n ω ∧
              ∀ i, (S : WithTop ℝ≥0) < capTime D hu hb i ω → n ≤ i := by
  filter_upwards [cover_time D hu hb S] with ω hw
  exact ⟨(Nat.find_spec (usable_exists (capTime D hu hb) S ω)).resolve_right
    (fun hn => hn hw.exists),fun _ hi => Nat.find_min' _ (Or.inl hi)⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem overlap_all (h : ∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
    Y ω = X i ω) :
    ∀ᵐ ω ∂P, ∀ i, (S : WithTop ℝ≥0) < capTime D hu hb i ω →
      ∀ j ≥ i, X i ω = X j ω := by
  filter_upwards [h] with ω hw
  exact fun i hi j hij => (hw i hi).symm.trans (hw j (hi.trans_le (capTime_mono D hu hb hij ω)))

end Unified.Theory10

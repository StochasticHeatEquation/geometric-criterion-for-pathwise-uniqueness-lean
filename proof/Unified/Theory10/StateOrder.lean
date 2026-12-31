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
open TopologicalSpace

abbrev BasisFamily := Finset ↥(countableBasis ℝ)

def openUnion (d : BasisFamily) := ⋃ i ∈ d, (i : Set ℝ)

theorem openUnion_open (d : BasisFamily) : IsOpen (openUnion d) :=
  isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis i.property

theorem cover_between {s t : Set ℝ} (hs : IsCompact s) (ht : IsOpen t) (hst : s ⊆ t) :
    ∃ d : BasisFamily, s ⊆ openUnion d ∧ openUnion d ⊆ t := by
  let b := {i : ↥(countableBasis ℝ) | (i : Set ℝ) ⊆ t}
  have he : s ⊆ ⋃ i ∈ b, (i : Set ℝ) := by
    intro x hx
    obtain ⟨u,hu,hx',ht'⟩ := (isBasis_countableBasis ℝ).isOpen_iff.mp ht x (hst hx)
    exact mem_iUnion₂.mpr ⟨⟨u,hu⟩,ht',hx'⟩
  obtain ⟨d,hd,hf,hsd⟩ := hs.elim_finite_subcover_image (b := b)
    (c := fun i => (i : Set ℝ)) (fun i _ => isOpen_of_mem_countableBasis i.property) he
  refine ⟨hf.toFinset,?_,?_⟩
  · simpa only [openUnion,Set.Finite.mem_toFinset] using hsd
  exact iUnion₂_subset fun i hi => hd (hf.mem_toFinset.mp hi)

theorem measure_order {μ ν : FiniteMeasure ℝ}
    (h : ∀ d, μ.toMeasure (openUnion d) ≤ ν.toMeasure (openUnion d)) :
    μ.toMeasure ≤ ν.toMeasure := by
  apply Measure.le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen ν.toMeasure]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hu => ?_
  refine (measure_mono hs).trans ?_
  rw [hu.measure_eq_iSup_isCompact μ.toMeasure]
  refine iSup_le fun k => iSup_le fun hk => iSup_le fun hc => ?_
  obtain ⟨d,hd,hd'⟩ := cover_between hc hu hk
  exact (measure_mono hd).trans ((h d).trans (measure_mono hd'))

def setTest (d : BasisFamily) := (openUnion d).indicator (1 : ℝ → ℝ)

theorem setTest_meas (d : BasisFamily) : Measurable (setTest d) :=
  measurable_const.indicator (openUnion_open d).measurableSet

theorem setTest_bounds (d : BasisFamily) (x : ℝ) : 0 ≤ setTest d x ∧ ‖setTest d x‖ ≤ 1 := by
  by_cases hx : x ∈ openUnion d <;> simp [setTest,hx]

theorem order_of_tests {μ ν : FiniteMeasure ℝ}
    (h : ∀ d, pair μ (setTest d) ≤ pair ν (setTest d)) :
    μ.toMeasure ≤ ν.toMeasure := by
  apply measure_order
  intro d
  have he := h d
  simp only [pair,setTest,integral_indicator_one (openUnion_open d).measurableSet] at he
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp he

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem ae_measure_order {Y' : Ω → FiniteMeasure ℝ}
    (h : ∀ d, evaluate Y (setTest d) ≤ᵐ[P] evaluate Y' (setTest d)) :
    ∀ᵐ ω ∂P, (Y ω).toMeasure ≤ (Y' ω).toMeasure := by
  filter_upwards [ae_all_iff.mpr h] with ω hw
  exact order_of_tests hw

end Unified.Theory10

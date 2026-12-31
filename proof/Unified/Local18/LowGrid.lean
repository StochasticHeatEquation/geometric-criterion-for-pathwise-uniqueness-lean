import Unified.Local18.FirstCrossing
import Mathlib.Data.Finset.Max

/-! On a finite deterministic grid, pay for a low reading only at
its earliest occurrence. The grid can be enumerated in any order.
Only comparisons to the one fixed terminal time are required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

def lowGrid (Y : ℝ≥0 → Ω → ℝ) (S : Finset ℝ≥0) (ε : ℝ) : Set Ω :=
  {ω | ∃ s ∈ S, Y s ω < ε}

theorem low_grid_meas (ad : ∀ s, Measurable[F s] (Y s))
    (S : Finset ℝ≥0) (ε : ℝ) (hs : ∀ s ∈ S, s ≤ T) :
    MeasurableSet[F T] (lowGrid Y S ε) := by
  rw [show lowGrid Y S ε = ⋃ s ∈ S, {ω | Y s ω < ε} by ext ω; simp [lowGrid]]
  exact MeasurableSet.biUnion (Finset.countable_toSet S) fun s h =>
    F.mono (hs s h) _ (measurableSet_lt (ad s) measurable_const)

theorem finite_low_cost (ad : ∀ s, Measurable[F s] (Y s))
    (hi : ∀ s, Integrable (Y s) P)
    (test : ∀ s ≤ T, ∀ B, MeasurableSet[F s] B →
      (∫ ω in B, Y T ω ∂P) ≤ ∫ ω in B, Y s ω ∂P)
    (ε : ℝ) (S : Finset ℝ≥0) (hs : ∀ s ∈ S, s ≤ T) :
    (∫ ω in lowGrid Y S ε, Y T ω ∂P) ≤ ∫ _ in lowGrid Y S ε, ε ∂P := by
  induction S using Finset.induction_on_max with
  | empty => simp [lowGrid]
  | insert s S hmax ih =>
    have hm := low_grid_meas (T := s) ad S ε (fun u hu => (hmax u hu).le)
    let D := {ω | Y s ω < ε} \ lowGrid Y S ε
    have md : MeasurableSet[F s] D := (measurableSet_lt (ad s) measurable_const).diff hm
    have md' := F.le s _ md
    have hd : Disjoint (lowGrid Y S ε) D := disjoint_sdiff_right
    have he : lowGrid Y (insert s S) ε = lowGrid Y S ε ∪ D := by
      ext ω
      simp only [lowGrid,D,mem_ofPred_eq,Finset.mem_insert,Set.mem_union,Set.mem_sdiff]
      grind
    have ec := (test s (hs s (Finset.mem_insert_self ..)) D md).trans
      (setIntegral_mono_on (hi s).integrableOn (integrable_const ε) md'
        (fun _ hw => hw.1.le))
    rw [he,setIntegral_union hd md' (hi T).integrableOn (hi T).integrableOn,
      setIntegral_union hd md' (integrable_const ε) (integrable_const ε)]
    exact add_le_add (ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))) ec

theorem low_cost (ad : ∀ s, Measurable[F s] (Y s)) (hi : ∀ s, Integrable (Y s) P)
    (test : ∀ s ≤ T, ∀ B, MeasurableSet[F s] B →
      (∫ ω in B, Y T ω ∂P) ≤ ∫ ω in B, Y s ω ∂P)
    (d : ℕ → ℝ≥0) (hd : ∀ i, d i ≤ T) {ε : ℝ} (he : 0 ≤ ε) :
    (∫ ω in {ω | ∃ i, Y (d i) ω < ε}, Y T ω ∂P) ≤ ε := by
  let S := fun N => (Finset.range N).image d
  have hs (N) (s) (h : s ∈ S N) : s ≤ T := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hd i
  let D := fun N => lowGrid Y (S N) ε
  have hm (N) : MeasurableSet (D N) := F.le T _ (low_grid_meas ad _ _ (hs N))
  have mono : Monotone D := by
    rintro N M h ω ⟨s,hs',he'⟩
    exact ⟨s,Finset.image_mono d (Finset.range_mono h) hs',he'⟩
  have un : {ω | ∃ i, Y (d i) ω < ε} = ⋃ N, D N := by
    ext ω
    constructor
    · rintro ⟨i,h⟩
      exact mem_iUnion.mpr ⟨i+1,d i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (Nat.lt_succ_self i)),h⟩
    intro h
    obtain ⟨N,s,hs',he'⟩ := mem_iUnion.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs'
    exact ⟨i,he'⟩
  rw [un]
  refine le_of_tendsto (tendsto_setIntegral_of_monotone hm mono (hi T).integrableOn) ?_
  filter_upwards with N
  refine (finite_low_cost ad hi test ε (S N) (hs N)).trans ?_
  simpa using setIntegral_le_integral (μ := P) (s := D N)
    (integrable_const ε) (ae_of_all _ fun _ => he)

end Unified.Local18

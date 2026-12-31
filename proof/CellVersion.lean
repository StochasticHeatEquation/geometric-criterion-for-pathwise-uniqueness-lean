import CellFinal
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Recover a continuous path reader from adaptivity to the completed input
history. No simultaneous exceptional set for uncountably many coordinates
is used in obtaining the reader. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight
namespace DotCM.Cells
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : Finset ℤ}

theorem standard_factor [P.IsComplete] {E : Type*} [n : MeasurableSpace E]
    {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {X : Ω → E} (hx : Measurable X) {Y : Ω → A}
    (hy : Measurable[aug P (MeasurableSpace.comap X n)] Y) :
    ∃ f : E → A, Measurable f ∧ Y =ᵐ[P] f ∘ X := by
  let g := fun z : ℝ => (1 + Real.exp z)⁻¹
  have mg : Measurable g := (measurable_const.add measurable_id.exp).inv
  have ig : Function.Injective g := by
    intro a b h
    simpa only [g,inv_inj,add_right_inj,Real.exp_eq_exp] using h
  have e := (mg.measurableEmbedding ig).comp (measurableEmbedding_embeddingReal A)
  have bounded : ∀ᵐ ω ∂P, (g ∘ embeddingReal A ∘ Y) ω ∈ Icc 0 1 := by
    refine ae_of_all _ fun ω => ?_
    change (1 + Real.exp (embeddingReal A (Y ω)))⁻¹ ∈ Icc (0:ℝ) 1
    exact ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  obtain ⟨f,hf,_,he⟩ := past_factor hx (e.measurable.comp hy) zero_le_one bounded
  refine ⟨e.invFun ∘ f,e.measurable_invFun.comp hf,?_⟩
  filter_upwards [he] with ω h
  exact (e.leftInverse_invFun (Y ω)).symm.trans (congrArg e.invFun h)

variable (W : WhiteNoise P F)

theorem raw_le_all (t : ℝ≥0) : W.rawFiltration t ≤
    MeasurableSpace.comap (totalWhite W) inferInstance := by
  apply (raw_left W t).trans
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (left_meas t).comap_le

variable [F.IsComplete P] [F.IsRightContinuous]

theorem path_factor {Y : ℝ≥0 → Ω → State S}
    (ha : ∀ i t, Measurable[aug P (W.rawFiltration t)] (fun ω => Y t ω i))
    (hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => Y t ω i)) :
    ∃ X : ℝ≥0 → NoiseRecord → State S,
      (∀ t, Measurable (X t)) ∧ (∀ w i, Continuous (fun t => X t w i)) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t (totalWhite W ω)) := by
  classical
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  let G (i : S) (ω : Ω) : C(ℝ≥0,ℝ) :=
    if h : Continuous (fun t => Y t ω i) then ⟨_,h⟩ else 0
  have he (i : S) : ∀ᵐ ω ∂P, ∀ t, Y t ω i = G i ω t := by
    filter_upwards [hc] with ω h t
    simp [G,h i]
  have hm (i : S) : Measurable[aug P (MeasurableSpace.comap (totalWhite W) inferInstance)]
      (G i) := by
    suffices hh : ∀ t, Measurable[aug P (MeasurableSpace.comap (totalWhite W) inferInstance)]
        (fun ω => G i ω t) by
      let : MeasurableSpace Ω := aug P (MeasurableSpace.comap (totalWhite W) inferInstance)
      exact ContinuousMap.measurable_iff_eval.mpr hh
    intro t B hB
    obtain ⟨A,hA,h⟩ := ((ha i t).mono (aug_mono (raw_le_all W t)) le_rfl) hB
    refine ⟨A,hA,?_⟩
    filter_upwards [he i,h] with ω e he'
    simp only [mem_preimage] at he' ⊢
    rw [← e t]
    exact he'
  choose X hX ex using fun i => standard_factor (total_meas W) (hm i)
  refine ⟨fun t w i => X i w t,fun t => Measurable.of_eval fun i =>
    ContinuousMap.measurable_iff_eval.mp (hX i) t,fun w i => (X i w).continuous,?_⟩
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr ex] with ω h e t
  funext i
  exact (h i t).trans (congrArg (fun p : C(ℝ≥0,ℝ) => p t) (e i))

theorem lift_unit : MeasurePreserving (readInput W trivialLaw (fun _ => ())) P (law W trivialLaw) := by
  refine input_mp W trivialLaw measurable_const ?_ (indepFun_const_right _ _)
  rw [Measure.map_const,measure_univ,one_smul]

theorem lift_past (t : ℝ≥0) :
    Measurable[history W trivialLaw t] (fun x => leftRecord t (input W trivialLaw x).1) := by
  suffices hh : ∀ A, Measurable[history W trivialLaw t]
      (fun x => leftRecord t (input W trivialLaw x).1 A) by
    let : MeasurableSpace (Experiment W) := history W trivialLaw t
    exact Measurable.of_eval hh
  intro A
  exact (noise_raw W trivialLaw t (leftSet A t) (fun _ h => h.2)).mono
    (le_usual (P:=law W trivialLaw) (raw W trivialLaw) t) le_rfl

theorem lift_adapted {Y : ℝ≥0 → Ω → State S} {X : ℝ≥0 → NoiseRecord → State S}
    (ha : ∀ i t, Measurable[aug P (W.rawFiltration t)] (fun ω => Y t ω i))
    (hm : ∀ t, Measurable (X t))
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t (totalWhite W ω)) (i : S) :
    Adapted (history W trivialLaw) (fun t x => pathRead W X t x i) := by
  intro t
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  obtain ⟨f,hf,ef⟩ := standard_factor ((left_meas t).comp (total_meas W))
    ((ha i t).mono (aug_mono (raw_left W t)) le_rfl)
  have had := hf.comp (lift_past W t)
  have hx : Measurable (fun x => pathRead W X t x i) :=
    ((measurable_pi_apply i).comp (hm t)).comp (input_meas W trivialLaw).fst
  have hap := had.mono ((history W trivialLaw).le t) le_rfl
  have hEq : (fun x => pathRead W X t x i) =ᵐ[law W trivialLaw]
      (fun x => f (leftRecord t (input W trivialLaw x).1)) := by
    rw [← (lift_unit W).map_eq]
    apply (ae_map_iff (lift_unit W).measurable.aemeasurable (measurableSet_eq_fun hx hap)).mpr
    filter_upwards [he,ef] with ω h e
    exact (congrFun (h t).symm i).trans e
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=law W trivialLaw) (had hB)
  filter_upwards [hEq] with x e
  simp only [mem_preimage,Function.comp_apply,e]

end DotCM.Cells
#print axioms DotCM.Cells.path_factor
#print axioms DotCM.Cells.lift_adapted

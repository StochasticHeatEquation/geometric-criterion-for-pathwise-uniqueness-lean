import Unified.RenewJoint

/-! Recover the law on the space of measures itself. Count versions on
uncountably many windows need only agree separately almost surely. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration ℝ≥0 m} {a : Index}

@[instance_reducible] private def visible (a : Index) (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurableSpace (Measure Point) where
  MeasurableSet' A := ∃ B : Set (Window a → ℕ), MeasurableSet B ∧
    ∀ (F : Filtration ℝ≥0 m) (D : MarkedPRM a P F), D.N ⁻¹' A =ᵐ[P] profile D.count id ⁻¹' B
  measurableSet_empty := ⟨∅, MeasurableSet.empty, fun _ _ => EventuallyEqSet.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B,hB,h⟩
    refine ⟨Bᶜ,hB.compl,fun F D => ?_⟩
    filter_upwards [h F D] with ω hw
    exact not_congr hw
  measurableSet_iUnion := by
    intro A hA
    choose B hB he using hA
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, fun F D => ?_⟩
    filter_upwards [ae_all_iff.mpr fun n => he n F D] with ω hw
    simp only [preimage_iUnion,Set.mem_iUnion]
    exact exists_congr hw

theorem prm_event (P : Measure Ω) [IsProbabilityMeasure P] (a : Index)
    {A : Set (Measure Point)} (hA : MeasurableSet A) :
    ∃ B : Set (Window a → ℕ), MeasurableSet B ∧
      ∀ (F : Filtration ℝ≥0 m) (D : MarkedPRM a P F), D.N ⁻¹' A =ᵐ[P] profile D.count id ⁻¹' B := by
  suffices (inferInstance : MeasurableSpace (Measure Point)) ≤ visible a P from this A hA
  refine iSup₂_le fun S hS => ?_
  intro U hU
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  let A (n : ℕ) : Window a := ⟨S ∩ spanningSets (intensity a) n,
    hS.inter (measurableSet_spanningSets _ _),
    ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
  let f := fun x : Window a → ℕ => ⨆ n : ℕ, (x (A n) : ℝ≥0∞)
  have hm : Measurable f := Measurable.iSup fun n => (measurable_of_countable (f := fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_pi_apply (A n))
  refine ⟨f ⁻¹' V,hm hV,fun H D => ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => D.version (A n)] with ω hw
  have h : D.N ω S = f (profile D.count id ω) := by
    have hi : Monotone (fun n => (A n).carrier) :=
      fun _ _ hnm => inter_subset_inter_right _ (monotone_spanningSets _ hnm)
    have he : (⋃ n, (A n).carrier) = S := by
      simp only [A, ← inter_iUnion, iUnion_spanningSets, inter_univ]
    have hl := hi.measure_iUnion (μ := D.N ω)
    rw [he] at hl
    exact hl.trans (iSup_congr hw)
  exact iff_of_eq (congrArg (· ∈ V) h)

theorem prm_law (D : MarkedPRM a P F) (E : MarkedPRM a P G) :
    P.map D.N = P.map E.N := by
  ext A hA
  obtain ⟨B,hB,h⟩ := prm_event P a hA
  have hd : Measurable (profile D.count id) := measurable_pi_iff.mpr fun _ => D.measurable _
  have he : Measurable (profile E.count id) := measurable_pi_iff.mpr fun _ => E.measurable _
  rw [Measure.map_apply (Measure.measurable_of_measurable_coe _ D.eval) hA,
    Measure.map_apply (Measure.measurable_of_measurable_coe _ E.eval) hA,
    measure_congr (h F D),measure_congr (h G E), ← Measure.map_apply hd hB,
    ← Measure.map_apply he hB,count_joint D E id]

variable [F.IsComplete P] [F.IsRightContinuous] {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {S : Type*} [MeasurableSpace S] {Z : Ω → S}

theorem prm_independent (D : MarkedPRM a P F) :
    Indep hτ.measurableSpace (MeasurableSpace.comap (randomPRM D hτ).N inferInstance) P := by
  rw [Indep_iff]
  intro U V hU hV
  obtain ⟨A,hA,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  obtain ⟨B,hB,h⟩ := prm_event P a hA
  have he := h _ (randomPRM D hτ)
  rw [measure_congr he,measure_congr (show U ∩ _ =ᵐ[P] U ∩ _ from
    EventuallyEqSet.inter EventuallyEqSet.rfl he)]
  have hi := random_initial D hτ
  rw [Indep_iff] at hi
  exact hi U _ hU ⟨B,hB,rfl⟩

theorem prm_joint_past (D : MarkedPRM a P F) (hz : Measurable[hτ.measurableSpace] Z) :
    P.map (fun ω => (Z ω,(randomPRM D hτ).N ω)) =
      (P.map Z).prod (P.map D.N) := by
  have hm : Measurable Z := hz.mono hτ.measurableSpace_le le_rfl
  have hd : Measurable (randomPRM D hτ).N :=
    Measure.measurable_of_measurable_coe _ (randomPRM D hτ).eval
  have hi : IndepFun Z (randomPRM D hτ).N P :=
    indep_of_indep_of_le_left (prm_independent hτ D) hz.comap_le
  rw [hi.map_prod_eq_prod_map_map hm.aemeasurable hd.aemeasurable,prm_law (randomPRM D hτ) D]
end Unified.Shift

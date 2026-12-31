import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal NNReal
namespace SHEG14.Marking
variable {S Ω V : Type*} [mS : MeasurableSpace S] [m : MeasurableSpace Ω] [v : MeasurableSpace V]
  {P : Measure Ω} {Q : Measure V} {μ : Measure S}

abbrev W (μ : Measure S) := {A : Set S // MeasurableSet A ∧ μ A ≠ ∞}
abbrev Codes (μ : Measure S) := W μ → ℕ
def code (c : W μ → Ω → ℕ) (ω : Ω) : Codes μ := fun A => c A ω

theorem coord_ext {I : Type*} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → I → ℕ} {Y : V → I → ℕ} (hx : Measurable X) (hy : Measurable Y)
    (he : ∀ s : Finset I, P.map (fun ω (i : s) => X ω i) =
      Q.map (fun ω (i : s) => Y ω i)) : P.map X = Q.map Y := by
  have mx (s : Finset I) : Measurable (fun ω (i : s) => X ω i) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp hx
  have my (s : Finset I) : Measurable (fun ω (i : s) => Y ω i) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp hy
  apply ext_of_generate_finite (measurableCylinders (fun _ : I => ℕ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro U hu
    obtain ⟨s,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hu
    rw [Measure.map_apply hx (hT.cylinder s),Measure.map_apply hy (hT.cylinder s)]
    have hh := congrArg (fun M : Measure (s → ℕ) => M T) (he s)
    rw [Measure.map_apply (mx s) hT,
      Measure.map_apply (my s) hT] at hh
    exact hh
  · have h := congrArg (fun M : Measure ((∅ : Finset I) → ℕ) => M univ) (he ∅)
    rw [Measure.map_apply hx .univ,Measure.map_apply hy .univ]
    rw [Measure.map_apply (mx ∅) .univ,
      Measure.map_apply (my ∅) .univ] at h
    exact h

theorem coord_congr {I : Type*} [IsFiniteMeasure P]
    {X Y : Ω → I → ℕ} (hx : Measurable X) (hy : Measurable Y)
    (he : ∀ i, ∀ᵐ ω ∂P, X ω i = Y ω i) : P.map X = P.map Y := by
  apply coord_ext hx hy
  intro s
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i : s => he i] with ω h
  exact funext h

theorem disjoint_family {I : Type*} [Fintype I] (A : I → W μ) :
    ∃ (k : ℕ) (B : Fin k → W μ) (J : I → Finset (Fin k)),
      Pairwise (fun i j => Disjoint (B i).val (B j).val) ∧
      ∀ i, (A i).val = ⋃ j ∈ J i, (B j).val := by
  classical
  let codeAt (x : S) := fun i : I => decide (x ∈ (A i).val)
  have hc : Measurable codeAt := by
    apply Measurable.of_eval
    intro i
    have e : (fun x => codeAt x i) = (fun x => if x ∈ (A i).val then true else false) := by
      funext x
      by_cases h : x ∈ (A i).val <;> simp [codeAt,h]
    rw [e]
    exact Measurable.ite (A i).property.1 measurable_const measurable_const
  let f := (Fintype.equivFin (I → Bool)).symm
  let U := ⋃ i, (A i).val
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i => (A i).property.1
  have hf : μ U ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_le _)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).property.2
  let B := fun j : Fin (Fintype.card (I → Bool)) => (⟨U ∩ codeAt ⁻¹' {f j},
    hU.inter (hc (measurableSet_singleton _)),ne_top_of_le_ne_top hf
      (measure_mono inter_subset_left)⟩ : W μ)
  refine ⟨_,B,fun i => Finset.univ.filter (fun j => f j i = true),?_,?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (f.injective
      ((show codeAt _ = f i from hi.2).symm.trans hj.2))
  · intro i
    ext x
    simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨f.symm (codeAt x),by simp [codeAt,h],mem_iUnion.mpr ⟨i,h⟩,
        show codeAt x = f (f.symm (codeAt x)) by simp⟩
    · rintro ⟨j,h,_,hx⟩
      rw [← show codeAt x = f j from hx] at h
      simpa [codeAt] using h

theorem recount {I : Type*} [Fintype I] {c : W μ → Ω → ℕ} {N : Ω → Measure S}
    (h : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞))
    (A : I → W μ) (k : ℕ) (B : Fin k → W μ) (J : I → Finset (Fin k))
    (hd : Pairwise (fun i j => Disjoint (B i).val (B j).val))
    (he : ∀ i, (A i).val = ⋃ j ∈ J i, (B j).val) :
    (fun ω i => c (A i) ω) =ᵐ[P] fun ω i => ∑ j ∈ J i, c (B j) ω := by
  filter_upwards [ae_all_iff.mpr fun i => h (A i),ae_all_iff.mpr fun j => h (B j)] with ω ha hb
  funext i
  have he' := ha i
  rw [he,measure_biUnion_finset (fun j _ l _ hj => hd hj)
    (fun j _ => (B j).property.1)] at he'
  simp_rw [hb] at he'
  exact_mod_cast he'.symm

theorem code_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : W μ → Ω → ℕ} {d : W μ → V → ℕ} {N : Ω → Measure S} {M : V → Measure S}
    (hc : ∀ A, Measurable (c A)) (hd : ∀ A, Measurable (d A))
    (hn : ∀ A, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞))
    (hm : ∀ A, ∀ᵐ ω ∂Q, M ω A.val = (d A ω : ℝ≥0∞))
    (hl : ∀ A, P.map (c A) = Q.map (d A))
    (hi : ∀ (k : ℕ) (A : Fin k → W μ), Pairwise (fun i j => Disjoint (A i).val (A j).val) →
      iIndepFun (fun i => c (A i)) P)
    (hj : ∀ (k : ℕ) (A : Fin k → W μ), Pairwise (fun i j => Disjoint (A i).val (A j).val) →
      iIndepFun (fun i => d (A i)) Q) : P.map (code c) = Q.map (code d) := by
  apply coord_ext (Measurable.of_eval hc) (Measurable.of_eval hd)
  intro s
  let A : s → W μ := Subtype.val
  obtain ⟨k,B,J,hB,he⟩ := disjoint_family A
  change P.map (fun ω i => c (A i) ω) = Q.map (fun ω i => d (A i) ω)
  rw [Measure.map_congr (recount hn A k B J hB he),
    Measure.map_congr (recount hm A k B J hB he)]
  let sumUp (x : Fin k → ℕ) := fun i => ∑ j ∈ J i, x j
  have hs : Measurable sumUp := by unfold sumUp; fun_prop
  have e : P.map (fun ω i => c (B i) ω) = Q.map (fun ω i => d (B i) ω) := by
    rw [(hi k B hB).map_fun_eq_pi_map (fun i => (hc _).aemeasurable),
      (hj k B hB).map_fun_eq_pi_map (fun i => (hd _).aemeasurable)]
    simp_rw [hl]
  have el := congrArg (fun ν : Measure (Fin k → ℕ) => ν.map sumUp) e
  rw [Measure.map_map hs (Measurable.of_eval fun _ => hc _),
    Measure.map_map hs (Measurable.of_eval fun _ => hd _)] at el
  exact el

theorem simultaneous [CountablyGenerated S] [SigmaFinite μ]
    {N M : Ω → Measure S} {c : W μ → Ω → ℕ}
    (hh : ∀ A : W μ, ∀ᵐ ω ∂P, N ω A.val = (c A ω : ℝ≥0∞) ∧ M ω A.val = (c A ω : ℝ≥0∞)) :
    N =ᵐ[P] M := by
  classical
  let G := natGeneratingSequence S
  have hG : mS = generateFrom (range G) := (generateFrom_natGeneratingSequence S).symm
  have hg (i) : MeasurableSet (G i) := by
    rw [hG]
    exact measurableSet_generateFrom (mem_range_self _)
  let C := fun s : Finset ℕ => ⋂ i ∈ s, G i
  have hc (s) : MeasurableSet (C s) :=
    MeasurableSet.biInter (Finset.countable_toSet s) fun i _ => hg i
  have hp : IsPiSystem (range C) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp [C,or_imp,forall_and]
  have ho : mS = generateFrom (range C) := by
    refine le_antisymm (hG.le.trans (generateFrom_mono ?_))
      (generateFrom_le (by rintro _ ⟨s,rfl⟩; exact hc s))
    rintro _ ⟨i,rfl⟩
    exact ⟨{i},by simp [C]⟩
  let test := fun i s => (⟨C s ∩ spanningSets μ i, (hc s).inter (measurableSet_spanningSets μ i),
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ i).ne
      (measure_mono inter_subset_right)⟩ : W μ)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun s => hh (test i s)] with ω hω
  have hu (i : ℕ) : N ω (spanningSets μ i) = (c (test i ∅) ω : ℝ≥0∞) ∧
      M ω (spanningSets μ i) = (c (test i ∅) ω : ℝ≥0∞) := by
    simpa [test,C] using hω i ∅
  apply Measure.ext_of_generateFrom_of_cover ho (countable_range (spanningSets μ)) hp
    (by rw [sUnion_range,iUnion_spanningSets])
  · rintro _ ⟨i,rfl⟩
    rw [(hu i).1]
    exact ENNReal.natCast_ne_top _
  · rintro _ ⟨i,rfl⟩ _ ⟨s,rfl⟩
    exact (hω i s).1.trans (hω i s).2.symm
  · rintro _ ⟨i,rfl⟩
    exact (hu i).1.trans (hu i).2.symm

end SHEG14.Marking

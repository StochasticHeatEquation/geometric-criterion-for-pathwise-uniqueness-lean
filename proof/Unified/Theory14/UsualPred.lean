import Unified.Theory14.UsualMean

/-! Finite-intensity generating rectangles. The coordinate change follows
Foundation Unified.PoissonPredictable. Including time zero in each test is
harmless for the two measures, and lets the cover span the entire space. -/
open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {δ : Measure Raw} [SigmaFinite δ]

def blocks (F : Filtration ℝ≥0 m) (δ : Measure Raw) : Set (Set (Ω × Raw)) :=
  {R | ∃ (s : ℝ≥0) (E : Set Ω) (B : Set Raw), MeasurableSet[F s] E ∧
    MeasurableSet B ∧ δ B ≠ ∞ ∧ (∀ p ∈ B, s < p.1 ∨ p.1 = 0) ∧ R = E ×ˢ B}

theorem blocks_pi (F : Filtration ℝ≥0 m) (δ : Measure Raw) : IsPiSystem (blocks F δ) := by
  rintro _ ⟨s,E,B,he,mb,fb,hb,rfl⟩ _ ⟨t,G,C,hg,mc,_,hc,rfl⟩ _
  refine ⟨max s t,E ∩ G,B ∩ C,(F.mono (le_max_left _ _) _ he).inter
    (F.mono (le_max_right _ _) _ hg),mb.inter mc,
    ne_top_of_le_ne_top fb (measure_mono inter_subset_left),?_,prod_inter_prod⟩
  intro p hp
  by_cases hz : p.1 = 0
  · exact Or.inr hz
  · exact Or.inl (max_lt ((hb p hp.1).resolve_right hz) ((hc p hp.2).resolve_right hz))

@[instance_reducible]
def field (F : Filtration ℝ≥0 m) (δ : Measure Raw) := MeasurableSpace.generateFrom (blocks F δ)

theorem field_le (F : Filtration ℝ≥0 m) (δ : Measure Raw) :
    field F δ ≤ (inferInstance : MeasurableSpace (Ω × Raw)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,E,B,he,mb,_,_,rfl⟩
  exact (F.le s _ he).prod mb

theorem field_rect (δ : Measure Raw) [SigmaFinite δ] {s : ℝ≥0} {E : Set Ω}
    {B : Set Raw} (he : MeasurableSet[F s] E) (mb : MeasurableSet B)
    (hb : ∀ p ∈ B, s < p.1 ∨ p.1 = 0) :
    MeasurableSet[field F δ] (E ×ˢ B) := by
  have eq : E ×ˢ B = ⋃ n : ℕ, E ×ˢ (B ∩ spanningSets δ n) := by
    rw [← prod_iUnion,← inter_iUnion,iUnion_spanningSets,inter_univ]
  rw [eq]
  exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom
    (show E ×ˢ (B ∩ spanningSets δ n) ∈ blocks F δ from
      ⟨s,E,_,he,mb.inter (measurableSet_spanningSets _ _),
        ne_top_of_le_ne_top (measure_spanningSets_lt_top δ n).ne
          (measure_mono inter_subset_right),fun p hp => hb p hp.1,rfl⟩)

theorem swap_pred (F : Filtration ℝ≥0 m) (δ : Measure Raw) [SigmaFinite δ] :
    Measurable[field F δ,F.predictable.prod inferInstance]
      (fun z : Ω × Raw => ((z.2.1,z.1),z.2.2)) := by
  apply Measurable.prodMk
  · rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro E he
      change MeasurableSet[field F δ] {x : Ω × Raw | (x.2.1,x.1) ∈ {0} ×ˢ E}
      convert field_rect (F := F) δ (s := 0) he zero_meas (fun _ hp => Or.inr hp) using 1
      ext x
      simp [zeroTime,and_comm]
    · intro s E he
      change MeasurableSet[field F δ] {x : Ω × Raw | (x.2.1,x.1) ∈ Ioi s ×ˢ E}
      convert field_rect (F := F) δ he (show MeasurableSet (past s)ᶜ from (past_meas s).compl)
        (fun _ hp => Or.inl (lt_of_not_ge hp)) using 1
      ext x
      simp [past,and_comm]
  · intro S hs
    change MeasurableSet[field F δ] {x : Ω × Raw | x.2.2 ∈ S}
    convert field_rect (F := F) δ (s := 0) (MeasurableSet.univ (α := Ω))
      (show MeasurableSet {p : Raw | p.2 ∈ S} from measurable_snd hs)
      (fun p _ => (show 0 ≤ p.1 from zero_le).lt_or_eq.imp_right Eq.symm) using 1
    ext x
    simp

theorem cover_mem (F : Filtration ℝ≥0 m) (δ : Measure Raw) [SigmaFinite δ] (n : ℕ) :
    (univ : Set Ω) ×ˢ spanningSets δ n ∈ blocks F δ :=
  ⟨0,_,_,MeasurableSet.univ,measurableSet_spanningSets δ n,
    (measure_spanningSets_lt_top δ n).ne,fun p _ => (show 0 ≤ p.1 from zero_le).lt_or_eq.imp_right Eq.symm,rfl⟩

theorem field_ext {Q : Measure Ω} [IsProbabilityMeasure Q] {ν : Measure (Ω × Raw)}
    (h : ∀ R ∈ blocks F δ, ν R = Q.prod δ R) :
    (Q.prod δ).trim (field_le F δ) = ν.trim (field_le F δ) := by
  apply Measure.ext_of_generateFrom_of_iUnion (blocks F δ)
    (fun n => (univ : Set Ω) ×ˢ spanningSets δ n) rfl (blocks_pi F δ)
    (by rw [← prod_iUnion,iUnion_spanningSets,univ_prod_univ]) (cover_mem F δ)
  · intro n
    rw [trim_measurableSet_eq _ (MeasurableSpace.measurableSet_generateFrom (cover_mem F δ n)),
      Measure.prod_prod,measure_univ,one_mul]
    exact (measure_spanningSets_lt_top δ n).ne
  · intro R hR
    have hr : MeasurableSet[field F δ] R := MeasurableSpace.measurableSet_generateFrom hR
    rw [trim_measurableSet_eq _ hr,trim_measurableSet_eq _ hr,h R hR]

end Unified.Theory14.Source.Lift

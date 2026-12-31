import L44.Columns

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK free_meas free_atom killed_atom Solves)
open Unified.Theory10.Window (slab lag slab_meas)
variable {A : Heat} {K : RowK} {B : TestFamily} {G : Ω → ℝ × ℝ → ℝ}

include hc in
omit [IsProbabilityMeasure P] in
theorem charge_meas (a : Index) (δ : ℝ) (hp : PredictableField F u) (ω : Ω) :
    Measurable (charge a δ c u ω) := by
  have hmc : Measurable (vecTest c ω) := (vec_meas hc.pred).comp measurable_prodMk_left
  have hmu : Measurable (vecTest u ω) := (vec_meas hp).comp measurable_prodMk_left
  exact (measurable_const.mul hmc).mul hmu

include hu hb hc in
omit [IsProbabilityMeasure P] in
theorem charge_mem (a : Index) (δ : ℝ) (hp : PredictableField F u) (hs : Square P T univ u) :
    ∀ᵐ ω ∂P, Integrable (charge a δ c u ω) (box T univ) := by
  have hfin : IsFiniteMeasure (box T U) := finite_box hb T
  have sub : box T U ≤ box T univ :=
    Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (subset_univ U))
  filter_upwards [hs] with ω hw
  have hi := (hw.mono_measure sub).integrable one_le_two
  have hi' : Integrable (charge a δ c u ω) (box T U) := by
    refine (hi.norm.const_mul (‖cost a δ‖ * L)).mono'
      (charge_meas hc a δ hp ω).aestronglyMeasurable ?_
    filter_upwards with p
    rw [charge,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc.bound ..) (norm_nonneg _)) (norm_nonneg _)
  have eq : (box T univ).restrict (Ioc 0 T ×ˢ U) = box T U := by
    unfold box
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod hu),
      inter_eq_self_of_subset_left (Set.prod_mono Subset.rfl (subset_univ U))]
  rw [← eq] at hi'
  have hi'' := (integrable_indicator_iff (measurableSet_Ioc.prod hu)).mpr hi'
  apply hi''.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  by_cases e : p.2 ∈ U
  · rw [indicator_of_mem (show p ∈ Ioc 0 T ×ˢ U from ⟨hp.1,e⟩)]
  simp [charge,hc.supp _ _ _ e,e]

include hu hc in
omit [IsProbabilityMeasure P] in
theorem drift_columns (a : Index) (A : Heat) (T : ℝ≥0) (δ : ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) :
    vectorDrift a T U δ (drive A T c u) ω =
      columns A T (box T univ) id (charge a δ c u ω) := by
  let B := Ioc 0 T ×ˢ U
  have sub : B ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) := Set.prod_mono Subset.rfl (subset_univ U)
  have hB : MeasurableSet B := measurableSet_Ioc.prod hu
  unfold vectorDrift columns box
  rw [← integral_smul]
  let f := fun p : ST => charge a δ c u ω p • A.atom T p.1 p.2
  have e := setIntegral_indicator (μ := timeSpace)
    (s := Ioc 0 T ×ˢ (univ : Set ℝ)) (f := f) hB
  rw [inter_eq_self_of_subset_right sub] at e
  refine Eq.trans ?_ (show (∫ p in B, f p ∂timeSpace) = ∫ p in Ioc 0 T ×ˢ (univ : Set ℝ),
    f p ∂timeSpace from ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hB] with p hp
    simp only [f,charge,cost,vecTest,drive,ite_eq_left hp.1.1,smul_smul,mul_assoc]
  rw [← e]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  by_cases h : p.2 ∈ U
  · exact indicator_of_mem (show p ∈ B from ⟨hp.1,h⟩) _
  simp [B,f,h,charge,hc.supp _ _ _ h]

include hu hb hc in
omit [IsProbabilityMeasure P] in
theorem drift_rep (a : Index) (δ : ℝ) (hp : PredictableField F u) (hs : Square P T univ u)
    (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] slab K T (s,y)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, vectorDrift a T U δ (drive A T c u) ω (realPoint z) =
      act (box T univ) (spread K 0) (charge a δ c u ω) z := by
  filter_upwards [charge_mem hu hb hc a δ hp hs] with ω hi
  rw [drift_columns hu hc a A T δ u ω]
  exact column_formula measurable_id (charge_meas hc a δ hp ω) hi T hk ha

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.charge_mem
#print axioms Unified.DotTakeover.L44.drift_columns
#print axioms Unified.DotTakeover.L44.drift_rep

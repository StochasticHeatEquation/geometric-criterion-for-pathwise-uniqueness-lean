import Unified.PoissonPredictable

/-!
Actual counts on predictable subsets of a deterministic finite window.
The pi-system and coordinate change follow Unified.PoissonPredictable.
The increasing-indicator argument adapts SheTheorem.IndicatorClosure
from mdramdani898-lab/she-pathwise-uniqueness-lean at
ae4f831b2135af23f32fa37b850ce843a59cafef (Apache-2.0).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal symmDiff
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

namespace MarkedPRM
variable (D : MarkedPRM a P F) (A : Window a) {E G : Set (Ω × Point)}

namespace CountProof

def centeredSection (E : Set (Ω × Point)) (ω : Ω) : ℝ :=
  (D.N ω).real (Prod.mk ω ⁻¹' E) - (intensity a).real (Prod.mk ω ⁻¹' E)

/-- Graph of the integral identified on the indicator and its actual count. -/
def Rep (E : Set (Ω × Point)) : Prop :=
  MeasurableSet E ∧ E ⊆ univ ×ˢ A.carrier ∧
    ∃ v : (elementary a P F).topologicalClosure,
      (v.val : Ω × Point → ℝ) =ᵐ[P.prod (intensity a)] E.indicator (fun _ ↦ (1 : ℝ)) ∧
      (D.integralL2 v : Ω → ℝ) =ᵐ[P] centeredSection D E

theorem product_fin (h : E ⊆ univ ×ˢ A.carrier) :
    (P.prod (intensity a)) E ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono h)
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) A.finite

omit m in
theorem section_fin (h : E ⊆ univ ×ˢ A.carrier) (ω : Ω) {μ : Measure Point}
    (hμ : μ A.carrier ≠ ∞) : μ (Prod.mk ω ⁻¹' E) ≠ ∞ :=
  ne_top_of_le_ne_top hμ (measure_mono fun p hp ↦ (h (show (ω,p) ∈ E from hp)).2)

theorem N_fin : ∀ᵐ ω ∂P, D.N ω A.carrier ≠ ∞ := by
  filter_upwards [D.version A] with ω hω
  simp [hω]

theorem empty : Rep D A ∅ := by
  refine ⟨.empty, empty_subset _, 0, ?_, ?_⟩
  · refine (Lp.coeFn_zero ℝ 2 (P.prod (intensity a))).trans (ae_of_all _ fun p ↦ ?_)
    simp
  · rw [map_zero]
    refine (Lp.coeFn_zero ℝ 2 P).trans (ae_of_all _ fun ω ↦ ?_)
    simp [centeredSection]

variable {D A}

theorem Rep.union (he : Rep D A E) (hg : Rep D A G) (hd : Disjoint E G) :
    Rep D A (E ∪ G) := by
  obtain ⟨me,se,u,hu,hu'⟩ := he
  obtain ⟨mg,sg,v,hv,hv'⟩ := hg
  refine ⟨me.union mg, union_subset se sg, u + v, ?_, ?_⟩
  · rw [indicator_union_of_disjoint hd]
    exact (Lp.coeFn_add u.val v.val).trans (hu.add hv)
  · rw [map_add]
    filter_upwards [Lp.coeFn_add (D.integralL2 u) (D.integralL2 v), hu', hv', N_fin D A]
      with ω hω huω hvω hn
    rw [hω, Pi.add_apply, huω, hvω]
    have hm := mg.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk ω))
    unfold centeredSection
    rw [preimage_union, measureReal_union (hd.preimage _) hm
        (section_fin A se ω hn) (section_fin A sg ω hn),
      measureReal_union (hd.preimage _) hm (section_fin A se ω A.finite) (section_fin A sg ω A.finite)]
    ring

theorem Rep.diff (he : Rep D A E) (hg : Rep D A G) (hd : G ⊆ E) :
    Rep D A (E \ G) := by
  obtain ⟨me,se,u,hu,hu'⟩ := he
  obtain ⟨mg,_,v,hv,hv'⟩ := hg
  refine ⟨me.diff mg, sdiff_subset.trans se, u - v, ?_, ?_⟩
  · rw [indicator_sdiff hd]
    exact (Lp.coeFn_sub u.val v.val).trans (hu.sub hv)
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (D.integralL2 u) (D.integralL2 v), hu', hv', N_fin D A]
      with ω hω huω hvω hn
    rw [hω, Pi.sub_apply, huω, hvω]
    have hm := mg.preimage (measurable_const.prodMk measurable_id : Measurable (Prod.mk ω))
    unfold centeredSection
    rw [preimage_sdiff, measureReal_sdiff (preimage_mono hd) hm (section_fin A se ω hn),
      measureReal_sdiff (preimage_mono hd) hm (section_fin A se ω A.finite)]
    ring

theorem Rep.increasing {f : ℕ → Set (Ω × Point)} (hm : Monotone f)
    (hf : ∀ n, Rep D A (f n)) : Rep D A (⋃ n, f n) := by
  choose ms ss v hv hv' using hf
  let μ := P.prod (intensity a)
  let U := ⋃ n, f n
  have mU : MeasurableSet U := .iUnion ms
  have sU : U ⊆ univ ×ˢ A.carrier := iUnion_subset ss
  have fin : μ U ≠ ∞ := product_fin A sU
  let w := indicatorConstLp 2 mU fin (1 : ℝ)
  have ht : Tendsto (fun n ↦ (v n).val) atTop (𝓝 w) := by
    have fs (n : ℕ) : μ (f n) ≠ ∞ := product_fin A (ss n)
    have he (n) : (v n).val = indicatorConstLp 2 (ms n) (fs n) (1 : ℝ) :=
      Lp.ext ((hv n).trans indicatorConstLp_coeFn.symm)
    simp_rw [he]
    apply tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    have hsub (n) : f n ⊆ U := subset_iUnion f n
    change Tendsto (fun n ↦ μ (f n ∆ U)) atTop (𝓝 0)
    simp_rw [symmDiff_of_le (hsub _)]
    have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => U \ f n)
      (fun n => (mU.diff (ms n)).nullMeasurableSet)
      (fun i j hij => sdiff_subset_sdiff_right (hm hij))
      ⟨0, ne_top_of_le_ne_top fin (measure_mono sdiff_subset)⟩
    have hem : (⋂ n, U \ f n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := mem_iInter.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (h 0).1
      exact (h i).2 hi
    simpa [hem, Function.comp_def] using hlim
  have hw : w ∈ (elementary a P F).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht (.of_forall fun n ↦ (v n).property)
  let z : (elementary a P F).topologicalClosure := ⟨w,hw⟩
  refine ⟨mU,sU,z,indicatorConstLp_coeFn (hs := mU) (hμs := fin),?_⟩
  have hz : Tendsto v atTop (𝓝 z) := tendsto_subtype_rng.mpr ht
  have ht' := (D.integralL2.continuous.tendsto z).comp hz
  obtain ⟨k,hk,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  filter_upwards [hl, ae_all_iff.mpr hv', N_fin D A] with ω hω he hn
  have hreal (ρ : Measure Point) (hρ : ρ A.carrier ≠ ∞) :
      Tendsto (fun n ↦ ρ.real (Prod.mk ω ⁻¹' f n)) atTop (𝓝 (ρ.real (Prod.mk ω ⁻¹' U))) := by
    have hm' : Monotone (fun n ↦ Prod.mk ω ⁻¹' f n) := fun _ _ hij ↦ preimage_mono (hm hij)
    have hlim := tendsto_measure_iUnion_atTop (μ := ρ) hm'
    rw [← preimage_iUnion] at hlim
    exact (ENNReal.tendsto_toReal (section_fin A sU ω hρ)).comp hlim
  have hlim : Tendsto (fun n ↦ centeredSection D (f n) ω) atTop (𝓝 (centeredSection D U ω)) :=
    (hreal _ hn).sub (hreal _ A.finite)
  exact tendsto_nhds_unique hω ((hlim.comp hk.tendsto_atTop).congr (fun i ↦ (he (k i)).symm))

theorem Rep.disjoint_iUnion {f : ℕ → Set (Ω × Point)}
    (hd : Pairwise (fun i j ↦ Disjoint (f i) (f j))) (hf : ∀ n, Rep D A (f n)) :
    Rep D A (⋃ n, f n) := by
  let g (n : ℕ) := ⋃ i < n, f i
  have hg (n) : Rep D A (g n) := by
    induction n with
    | zero => simpa [g] using empty D A
    | succ n ih =>
      have he : g (n+1) = g n ∪ f n := by
        ext x
        simp [g]
        grind
      rw [he]
      apply ih.union (hf n)
      exact Set.disjoint_iUnion_left.mpr fun i => Set.disjoint_iUnion_left.mpr fun hi => hd hi.ne
  have hmono : Monotone g := fun i j hij x hx => by
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k, lt_of_lt_of_le hk hij, hx⟩
  have he : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [g, mem_iUnion, exists_prop]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩, fun ⟨i,hi⟩ => ⟨i+1,i,Nat.lt_succ_self i,hi⟩⟩
  rw [← he]
  exact Rep.increasing hmono hg

private def gen (F : Filtration ℝ≥0 m) : Set (Set (Ω × Point)) :=
  {R | ∃ s : ℝ≥0, ∃ E, MeasurableSet[F s] E ∧ ∃ S : Set Point,
    MeasurableSet S ∧ (∀ p ∈ S, s < p.1) ∧ R = E ×ˢ S}

private theorem piGen : IsPiSystem (gen F) := by
  rintro _ ⟨s,E,hE,U,hU,hu,rfl⟩ _ ⟨t,G,hG,V,hV,hv,rfl⟩ _
  exact ⟨max s t, E ∩ G,
    (F.mono (le_max_left s t) _ hE).inter (F.mono (le_max_right s t) _ hG),
    U ∩ V, hU.inter hV, fun p hp => max_lt (hu p hp.1) (hv p hp.2), prod_inter_prod⟩

private def coords (p : Ω × Point) := ((p.2.1, p.1), p.2.2)

private theorem coordinates (F : Filtration ℝ≥0 m) (B : Set (Ω × Point))
    (hb : ∀ p ∈ B, 0 < p.2.1) :
    @Measurable B ((ℝ≥0 × Ω) × ℝ × ℝ)
      ((MeasurableSpace.generateFrom (gen F)).comap Subtype.val)
      (F.predictable.prod inferInstance) (fun p => coords p.val) := by
  let : MeasurableSpace B := (MeasurableSpace.generateFrom (gen F)).comap Subtype.val
  have basic (S) (hS : S ∈ gen F) : MeasurableSet ((Subtype.val : B → _) ⁻¹' S) :=
    ⟨S, MeasurableSpace.measurableSet_generateFrom hS, rfl⟩
  apply Measurable.prodMk
  · rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro E _
      change MeasurableSet {p : B | (coords p.val).1 ∈ {⊥} ×ˢ E}
      convert MeasurableSet.empty using 1
      ext p
      simp [coords, (hb _ p.property).ne']
    · intro s E he
      change MeasurableSet {p : B | (coords p.val).1 ∈ Ioi s ×ˢ E}
      convert basic (E ×ˢ {p : Point | s < p.1})
        ⟨s,E,he,_,measurableSet_lt measurable_const measurable_fst,fun _ h => h,rfl⟩ using 1
      ext p
      simp [coords, and_comm]
  · intro S hS
    convert basic (univ ×ˢ {p : Point | 0 < p.1 ∧ p.2 ∈ S})
      ⟨0,_,MeasurableSet.univ,{p : Point | 0 < p.1 ∧ p.2 ∈ S},(measurableSet_lt (measurable_const (a := (0:ℝ≥0))) measurable_fst).inter
        (measurable_snd hS),fun _ h => h.1,rfl⟩ using 1
    ext p
    simp [hb _ p.property]

variable (D A)

private theorem basic {U : Set (Ω × Point)} (hu : U ∈ gen F)
    (hsub : U ⊆ univ ×ˢ A.carrier) : Rep D A U := by
  obtain ⟨s,E,hE,V,hV,hv,rfl⟩ := hu
  rcases E.eq_empty_or_nonempty with h | ⟨ω,hω⟩
  · rw [h, empty_prod]
    exact empty D A
  have hf : intensity a V ≠ ∞ := ne_top_of_le_ne_top A.finite
    (measure_mono (fun p hp => (hsub (show (ω,p) ∈ E ×ˢ V from ⟨hω,hp⟩)).2))
  let b : Block a F := ⟨s,E,hE,⟨V,hV,hf⟩,hv⟩
  refine ⟨(F.le s _ hE).prod hV,hsub,b.inClosure P,?_,?_⟩
  · exact indicatorConstLp_coeFn (hs := (F.le s _ hE).prod hV) (hμs := product_fin A hsub)
  · rw [D.integralL2_block]
    refine (b.increment_memLp D).coeFn_toLp.trans ?_
    filter_upwards [D.version b.cell] with w hw
    change E.indicator (D.compensated b.cell) w = _
    by_cases h : w ∈ E
    · have he : Prod.mk w ⁻¹' (E ×ˢ V) = V := by ext; simp [h]
      rw [indicator_of_mem h,centeredSection,he]
      change (D.count b.cell w : ℝ) - _ = (D.N w).real b.cell.carrier - (intensity a).real b.cell.carrier
      simp [measureReal_def,hw]
    · have he : Prod.mk w ⁻¹' (E ×ˢ V) = ∅ := by ext; simp [h]
      simp [h,centeredSection,he]

theorem positive_box {B : Set (Ω × Point)} (hB : B ∈ gen F)
    (hsub : B ⊆ univ ×ˢ A.carrier) (hb : ∀ p ∈ B, 0 < p.2.1)
    {S : Set ((ℝ≥0 × Ω) × ℝ × ℝ)} (hs : MeasurableSet[F.predictable.prod inferInstance] S) :
    Rep D A (B ∩ coords ⁻¹' S) := by
  obtain ⟨T,ht,he⟩ := coordinates F B hb hs
  have eq : B ∩ coords ⁻¹' S = B ∩ T := by
    ext p
    exact and_congr_right fun hp => (Set.ext_iff.mp he (⟨p,hp⟩ : B)).symm
  rw [eq]
  clear he eq S hs
  induction T, ht using MeasurableSpace.induction_on_inter rfl (piGen (F := F)) with
  | empty => simpa using empty D A
  | basic U hu =>
    rcases (B ∩ U).eq_empty_or_nonempty with h|h
    · rw [h]; exact empty D A
    exact basic D A (piGen _ hB _ hu h) (inter_subset_left.trans hsub)
  | compl U _ ih =>
    rw [show B ∩ Uᶜ = B \ (B ∩ U) by ext; simp]
    exact (basic D A hB hsub).diff ih inter_subset_left
  | iUnion f hd _ ih =>
    rw [inter_iUnion]
    exact Rep.disjoint_iUnion
      (fun i j hij ↦ (hd hij).mono inter_subset_right inter_subset_right) ih

theorem null_box (hm : MeasurableSet E) (hs : E ⊆ univ ×ˢ A.carrier)
    (W : Window a) (hw : intensity a W.carrier = 0) (he : E ⊆ univ ×ˢ W.carrier) :
    Rep D A E := by
  have hE : (P.prod (intensity a)) E = 0 := measure_mono_null he (by rw [Measure.prod_prod, hw, mul_zero])
  have hz : ∀ᵐ ω ∂P, D.count W ω = 0 := by
    rw [ae_iff]
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (D.measurable W) (measurable_const (a := 0)))).mpr
    simpa [measureReal_def, hw] using D.void_probability W
  refine ⟨hm,hs,0,?_,?_⟩
  · refine (Lp.coeFn_zero ℝ 2 (P.prod (intensity a))).trans ?_
    have hnot : ∀ᵐ p ∂P.prod (intensity a), p ∉ E := by simpa [ae_iff] using hE
    filter_upwards [hnot] with p hp using (indicator_of_notMem hp _).symm
  · rw [map_zero]
    refine (Lp.coeFn_zero ℝ 2 P).trans ?_
    filter_upwards [hz,D.version W] with ω hω hn
    have he' : Prod.mk ω ⁻¹' E ⊆ W.carrier := fun _ hp ↦ (he hp).2
    have hn' : D.N ω W.carrier = 0 := by simp [hn,hω]
    simp [centeredSection, measureReal_def, measure_mono_null he' hn', measure_mono_null he' hw]

theorem set_measurable (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    MeasurableSet E := by
  have he : E = (E.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1} := by
    ext p
    by_cases hp : p ∈ E <;> simp [hp]
  rw [he]
  exact h.measurable (measurableSet_singleton _)

theorem represent (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) : Rep D A E := by
  let U := {p : Point | 0 < p.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_fst
  let B : Set (Ω × Point) := univ ×ˢ (A.carrier ∩ U)
  have hm : MeasurableSet B := MeasurableSet.univ.prod (A.measurable.inter hU)
  have hB : B ∈ gen F := ⟨0,_,MeasurableSet.univ,_,A.measurable.inter hU,fun _ hp ↦ hp.2,rfl⟩
  have hpos : Rep D A (B ∩ E) := by
    have hp := positive_box D A hB (fun _ hp ↦ ⟨hp.1,hp.2.1⟩) (fun _ hp ↦ hp.2.2)
      (h (measurableSet_singleton (1 : ℝ)))
    convert hp using 1
    ext p
    by_cases he : p ∈ E <;> simp [coords,he]
  let W := A.take Uᶜ hU.compl
  have hw : intensity a W.carrier = 0 := by
    have ht : ∀ᵐ p ∂intensity a, 0 < p.1 := by
      have ht' : ∀ᵐ t ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), 0 < t := by
        rw [ae_iff, show {t : ℝ≥0 | ¬ 0 < t} = {0} by ext; simp]
        apply nonpos_iff_eq_zero.mp
        exact (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
          (by simp)
      exact Measure.quasiMeasurePreserving_fst.ae ht'
    exact measure_mono_null inter_subset_right (ae_iff.mp ht)
  have hn : Rep D A (E \ B) := by
    apply null_box D A ((set_measurable h).diff hm) (sdiff_subset.trans hsub) W hw
    intro p hp
    exact ⟨mem_univ _, (hsub hp.1).2, fun hu ↦ hp.2 ⟨mem_univ _, (hsub hp.1).2, hu⟩⟩
  have hh := hpos.union hn (disjoint_sdiff_self_right.mono_left inter_subset_left)
  rwa [show (B ∩ E) ∪ (E \ B) = E by ext; simp; tauto] at hh

end CountProof

open CountProof

theorem count_indicator_memLp (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 (P.prod (intensity a)) :=
  memLp_indicator_const 2 (set_measurable h).nullMeasurableSet 1 (.inr (product_fin A hsub))

theorem predictable_count (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ))))
    (hf : MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 (P.prod (intensity a))) :
    (D.predictableIntegral h hf : Ω → ℝ) =ᵐ[P] fun ω ↦
      (D.N ω).real (Prod.mk ω ⁻¹' E) - (intensity a).real (Prod.mk ω ⁻¹' E) := by
  obtain ⟨_,_,v,hv,hv'⟩ := represent D A hsub h
  have he : (⟨hf.toLp _,h.mem_closure hf⟩ : (elementary a P F).topologicalClosure) = v :=
    Subtype.ext (Lp.ext (hf.coeFn_toLp.trans hv.symm))
  unfold predictableIntegral
  rw [he]
  exact hv'

/-- The deterministic intensity evaluated on a random section has the
product-measure integral. -/
theorem section_mass (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    Integrable (fun ω ↦ (intensity a).real (Prod.mk ω ⁻¹' E)) P ∧
    (∫ ω, (intensity a).real (Prod.mk ω ⁻¹' E) ∂P) = (P.prod (intensity a)).real E := by
  have hi : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) (P.prod (intensity a)) :=
    (integrable_indicator_iff (set_measurable h)).mpr (integrableOn_const (product_fin A hsub))
  have he (ω : Ω) :
      (intensity a).real (Prod.mk ω ⁻¹' E) =
      ∫ p, E.indicator (fun _ ↦ (1 : ℝ)) (ω,p) ∂intensity a := by
    have hm := (set_measurable h).preimage
      (measurable_const.prodMk measurable_id : Measurable (Prod.mk ω))
    change _ = ∫ p, (Prod.mk ω ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) p ∂intensity a
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi, integral_indicator_const _ (set_measurable h), smul_eq_mul, mul_one]

theorem predictable_count_integrable (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    Integrable (fun ω ↦ (D.N ω).real (Prod.mk ω ⁻¹' E)) P := by
  have hf := count_indicator_memLp (P := P) A hsub h
  have hi := (Lp.memLp (D.predictableIntegral h hf)).integrable one_le_two
  refine (hi.add (section_mass A hsub h P).1).congr ?_
  filter_upwards [D.predictable_count A hsub h hf] with ω hω
  rw [Pi.add_apply,hω,sub_add_cancel]

theorem predictable_count_mean (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    (∫ ω, (D.N ω).real (Prod.mk ω ⁻¹' E) ∂P) = (P.prod (intensity a)).real E := by
  have hf := count_indicator_memLp (P := P) A hsub h
  have he := (integral_congr_ae (D.predictable_count A hsub h hf)).symm.trans
    (D.predictable_centered h hf)
  rw [integral_sub (D.predictable_count_integrable A hsub h) (section_mass A hsub h P).1,
    (section_mass A hsub h P).2] at he
  exact sub_eq_zero.mp he

theorem predictable_count_version (hsub : E ⊆ univ ×ˢ A.carrier) :
    (fun ω ↦ ENNReal.ofReal ((D.N ω).real (Prod.mk ω ⁻¹' E))) =ᵐ[P]
      fun ω ↦ D.N ω (Prod.mk ω ⁻¹' E) := by
  filter_upwards [N_fin D A] with ω hω using ENNReal.ofReal_toReal (section_fin A hsub ω hω)

theorem predictable_count_aemeasurable (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    AEMeasurable (fun ω ↦ D.N ω (Prod.mk ω ⁻¹' E)) P :=
  (D.predictable_count_integrable A hsub h).aemeasurable.ennreal_ofReal.congr
    (D.predictable_count_version A hsub)

theorem predictable_count_lintegral (hsub : E ⊆ univ ×ˢ A.carrier)
    (h : MarkedPredictable F (E.indicator (fun _ ↦ (1 : ℝ)))) :
    (∫⁻ ω, D.N ω (Prod.mk ω ⁻¹' E) ∂P) = (P.prod (intensity a)) E := by
  rw [← lintegral_congr_ae (D.predictable_count_version A hsub),
    ← ofReal_integral_eq_lintegral_ofReal (D.predictable_count_integrable A hsub h)
      (ae_of_all _ fun _ ↦ measureReal_nonneg), D.predictable_count_mean A hsub h]
  exact ENNReal.ofReal_toReal (product_fin A hsub)

end MarkedPRM
end Unified.Stable

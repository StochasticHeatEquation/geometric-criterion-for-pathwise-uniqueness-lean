import Unified.PoissonIntegral
import SheTheorem.PredictableIntegral

/- The finite-box argument adapts the deterministic strategy of
SheTheorem.NativePredictableBox, PredictableSupport and PredictableIntegral
from mdramdani898-lab/she-pathwise-uniqueness-lean at
ae4f831b2135af23f32fa37b850ce843a59cafef (Apache-2.0). Here the measure
is the marked intensity, boxes are arbitrary finite spanning sets and
the coordinate order is sample, time, space, mark. -/
/-! Membership in the compensated integral domain. Only deterministic
closed-subspace and indicator lemmas are used from the signed SHE library. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
open SheTheorem (HasIndicator hasIndicator_inter_of_generateFrom boxedField_mem_of_indicators)

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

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

private theorem window_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (A : Window a) (ha : ∀ p ∈ A.carrier, 0 < p.1)
    {S : Set ((ℝ≥0 × Ω) × ℝ × ℝ)} (hs : MeasurableSet[F.predictable.prod inferInstance] S) :
    HasIndicator (elementary a P F).topologicalClosure
      ((univ ×ˢ A.carrier) ∩ coords ⁻¹' S) := by
  let B : Set (Ω × Point) := univ ×ˢ A.carrier
  have hB : B ∈ gen F := ⟨0,_,MeasurableSet.univ,_,A.measurable,ha,rfl⟩
  obtain ⟨T,ht,he⟩ := coordinates F B (fun _ h => ha _ h.2) hs
  have eq : B ∩ coords ⁻¹' S = B ∩ T := by
    ext p
    exact and_congr_right fun hp => (Set.ext_iff.mp he (⟨p,hp⟩ : B)).symm
  change HasIndicator _ (B ∩ _)
  rw [eq]
  have hi {U : Set (Ω × Point)} (hu : U ∈ gen F) (hsub : U ⊆ B) :
      HasIndicator (elementary a P F).topologicalClosure U := by
    obtain ⟨s,E,hE,V,hV,hv,rfl⟩ := hu
    rcases E.eq_empty_or_nonempty with h | ⟨ω,hω⟩
    · rw [h, empty_prod]
      exact HasIndicator.empty
    have hf : intensity a V ≠ ∞ := ne_top_of_le_ne_top A.finite
      (measure_mono (fun p hp => (hsub (show (ω,p) ∈ E ×ˢ V from ⟨hω,hp⟩)).2))
    let b : Block a F := ⟨s,E,hE,⟨V,hV,hf⟩,hv⟩
    have ht : (P.prod (intensity a)) (E ×ˢ V) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hf
    exact ⟨(F.le s _ hE).prod hV, ht, (b.inClosure P).property⟩
  apply hasIndicator_inter_of_generateFrom (Submodule.isClosed_topologicalClosure _)
    piGen (hi hB Subset.rfl) _ ht
  intro U hu
  rcases (B ∩ U).eq_empty_or_nonempty with h|h
  · rw [h]; exact HasIndicator.empty
  exact hi (piGen _ hB _ hu h) inter_subset_left

theorem positive_time_ae (P : Measure Ω) (a : Index) :
    ∀ᵐ p ∂P.prod (intensity a), 0 < p.2.1 := by
  have ht : ∀ᵐ t ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), 0 < t := by
    rw [ae_iff, show {t : ℝ≥0 | ¬ 0 < t} = {0} by ext; simp]
    apply nonpos_iff_eq_zero.mp
    apply (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
    simp
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae ht)

private theorem exhaust {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) {B : ℕ → Set α} (hm : ∀ n, MeasurableSet (B n))
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n) :
    Tendsto (fun n => (hf.indicator (hm n).nullMeasurableSet).toLp _) atTop
      (𝓝 (hf.toLp _)) := by
  let d := fun n x => ((B n).indicator f x - f x)^2
  have hlim : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun n => (((hf.indicator (hm n).nullMeasurableSet).sub hf).integrable_sq).1)
      hf.integrable_sq (fun n => ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ B n <;> simp [d, hx, sq_nonneg]
    · filter_upwards [he] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      simp [d, hn]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [Real.sqrt_zero] at h
  apply h.congr
  intro n
  let g := hf.indicator (hm n).nullMeasurableSet
  have heq : ‖g.toLp _ - hf.toLp _‖ ^ 2 = ∫ x, d n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [(g.sub hf).coeFn_toLp] with x hx
    simp [hx, d, sq]
  change Real.sqrt (∫ x, d n x ∂μ) = _
  rw [← heq, Real.sqrt_sq (norm_nonneg _)]

/-- Predictability in time and sample jointly with the Borel space-mark coordinates. -/
def MarkedPredictable (F : Filtration ℝ≥0 m) (f : Ω × Point → ℝ) : Prop :=
  Measurable[F.predictable.prod inferInstance]
    (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => f (p.1.2,p.1.1,p.2))

theorem MarkedPredictable.measurable {f : Ω × Point → ℝ}
    (hf : MarkedPredictable F f) : Measurable f := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => f (p.1.2,p.1.1,p.2)) :=
    Measurable.mono hf (MeasurableSpace.prod_mono h le_rfl) le_rfl
  exact hm.comp (show Measurable (coords (Ω := Ω)) by unfold coords; fun_prop)

/-- Every predictable square-integrable marked field belongs to the domain. -/
theorem MarkedPredictable.mem_closure {f : Ω × Point → ℝ}
    (h : MarkedPredictable F f) (hf : MemLp f 2 (P.prod (intensity a))) :
    hf.toLp f ∈ (elementary a P F).topologicalClosure := by
  let W (n : ℕ) : Window a :=
    ⟨spanningSets (intensity a) n ∩ {p : Point | 0 < p.1},
      (measurableSet_spanningSets _ _).inter (measurableSet_lt measurable_const measurable_fst),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_left)⟩
  let B (n : ℕ) : Set (Ω × Point) := univ ×ˢ (W n).carrier
  have hm (n) : MeasurableSet (B n) := MeasurableSet.univ.prod (W n).measurable
  have he : ∀ᵐ p ∂P.prod (intensity a), ∀ᶠ n in atTop, p ∈ B n := by
    filter_upwards [positive_time_ae P a] with p hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, spanningSets (intensity a) n by
      rw [iUnion_spanningSets]; exact mem_univ _)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ⟨mem_univ _, spanningSets_mono hn hk, hp⟩
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (exhaust hf hm he)
  refine Eventually.of_forall fun n => boxedField_mem_of_indicators
    (Submodule.isClosed_topologicalClosure _) (hm n) h.measurable hf ?_
  intro S hS
  exact window_indicator P F (W n) (fun _ hp => hp.2) (h hS)

namespace MarkedPRM
variable (D : MarkedPRM a P F) {f : Ω × Point → ℝ}
    (h : MarkedPredictable F f) (hf : MemLp f 2 (P.prod (intensity a)))

def predictableIntegral : Lp ℝ 2 P :=
  D.integralL2 ⟨hf.toLp f, h.mem_closure hf⟩

theorem predictable_isometry :
    (∫ ω, D.predictableIntegral h hf ω ^ 2 ∂P) = ∫ p, f p ^ 2 ∂P.prod (intensity a) := by
  apply (D.integralL2_isometry ⟨hf.toLp f, h.mem_closure hf⟩).trans
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp using congrArg (· ^ 2) hp

theorem predictable_centered : (∫ ω, D.predictableIntegral h hf ω ∂P) = 0 :=
  D.integralL2_centered _

end MarkedPRM
end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.predictable_isometry
#print axioms Unified.Stable.MarkedPRM.predictable_centered

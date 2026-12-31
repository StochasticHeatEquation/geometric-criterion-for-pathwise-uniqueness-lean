import DS5PhysicalMeans

/-! Conditional expectation on the original filtration at an arbitrary
cut, allowing a weight and a starting state as a single cut statistic.
Uses the product-measure argument from DS5Freeze and DS5Fibre. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DotCM.Mix
open DS5.Freeze (Averaged)
set_option maxHeartbeats 850000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Ξ : Type*} [MeasurableSpace Ξ] {Z : Ω → Ξ}
  {s : ℝ≥0} {G : Type*} [MeasurableSpace G] {g : Ω → G} {A : Set Ω}

theorem cut_law (mg : Measurable[F s] g) (mz : Measurable Z)
    (hi : Indep (F s) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet[F s] A) :
    MeasurePreserving (fun ω => (g ω,Z ω)) (P.restrict A)
      (((P.restrict A).map g).prod (P.map Z)) := by
  have m1 := mg.mono (F.le s) le_rfl
  have m2 := m1.prodMk mz
  refine ⟨m2,(Measure.prod_eq ?_).symm⟩
  intro S t hs ht
  rw [Measure.map_apply m2 (hs.prod ht),Measure.map_apply m1 hs,Measure.map_apply mz ht,
    Measure.restrict_apply' (F.le s A ha),Measure.restrict_apply' (F.le s A ha)]
  have e : (fun ω => (g ω,Z ω)) ⁻¹' (S ×ˢ t) ∩ A = (g ⁻¹' S ∩ A) ∩ (Z ⁻¹' t) := by
    ext ω
    exact and_right_comm
  rw [e]
  exact (Indep_iff _ _ _).mp hi _ _ ((mg hs).inter ha) ⟨t,ht,rfl⟩

theorem cut_section (mg : Measurable[F s] g) (mz : Measurable Z)
    (hi : Indep (F s) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet[F s] A) {r : G × Ξ → ℝ} (mr : Measurable r)
    (ir : Integrable (fun ω => r (g ω,Z ω)) P) :
    (∫ ω in A, r (g ω,Z ω) ∂P) = ∫ ω in A, ∫ β, r (g ω,Z β) ∂P ∂P := by
  have h := cut_law mg mz hi ha
  have g1 : MeasurePreserving g (P.restrict A) ((P.restrict A).map g) :=
    ⟨mg.mono (F.le s) le_rfl,rfl⟩
  have g2 : MeasurePreserving Z P (P.map Z) := ⟨mz,rfl⟩
  have k := g1.prod g2
  have i : Integrable (fun p : Ω × Ω => r (g p.1,Z p.2)) ((P.restrict A).prod P) :=
    (k.integrable_comp mr.aestronglyMeasurable).mpr
      ((h.integrable_comp mr.aestronglyMeasurable).mp ir.integrableOn)
  rw [← integral_map h.measurable.aemeasurable mr.aestronglyMeasurable,h.map_eq,← k.map_eq,
    integral_map k.measurable.aemeasurable mr.aestronglyMeasurable]
  exact integral_prod _ i

def frozenField (f : (G × Ξ) × XY → ℝ) (Z : Ω → Ξ)
    (x : G) (p : Ω × XY) : ℝ := f ((x,Z p.1),p.2)
def atCutField (f : (G × Ξ) × XY → ℝ) (Z : Ω → Ξ)
    (g : Ω → G) (p : Ω × XY) : ℝ := f ((g p.1,Z p.1),p.2)

variable {f : (G × Ξ) × XY → ℝ} {c C : ℝ}

theorem cut_integrable (mg : Measurable[F s] g) (mz : Measurable Z)
    (hi : Indep (F s) (MeasurableSpace.comap Z inferInstance) P)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hb : ∀ᵐ ω ∂P, Averaged P (frozenField f Z (g ω)) c C) :
    Integrable (atCutField f Z g) (P.prod area) := by
  have g1 : MeasurePreserving g P (P.map g) := ⟨mg.mono (F.le s) le_rfl,rfl⟩
  have g2 : MeasurePreserving Z P (P.map Z) := ⟨mz,rfl⟩
  have h := cut_law mg mz hi MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  have i := MeasurePreserving.id area
  apply ((h.prod i).integrable_comp mf.aestronglyMeasurable).mpr
  apply (((g1.prod g2).prod i).integrable_comp mf.aestronglyMeasurable).mp
  let B := fun p : Ω × Ω × XY => frozenField f Z (g p.1) p.2
  have mb : Measurable B := mf.comp (((g1.measurable.comp measurable_fst).prodMk
    (mz.comp measurable_snd.fst)).prodMk measurable_snd.snd)
  refine ((measurePreserving_prodAssoc P P area).integrable_comp mb.aestronglyMeasurable).mpr ?_
  · refine (integrable_prod_iff mb.aestronglyMeasurable).mpr ⟨hb.mono (fun ω hω => hω.1),?_⟩
    apply (integrable_const (μ:=P) (C/8)).mono'
      mb.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have e : (fun x => ‖B (ω,x)‖) = frozenField f Z (g ω) :=
      funext fun x => (Real.norm_eq_abs _).trans (abs_of_nonneg (hf _))
    rw [e,integral_prod _ hw.1]
    have b := hw.2.2
    simp only [mean,integral_const_mul] at b
    linarith only [b]


theorem cut_expectation (mg : Measurable[F s] g) (mz : Measurable Z)
    (hi : Indep (F s) (MeasurableSpace.comap Z inferInstance) P)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hb : ∀ᵐ ω ∂P, Averaged P (frozenField f Z (g ω)) c C) :
    Integrable (atCutField f Z g) (P.prod area) ∧
      P[mean (atCutField f Z g) | F s] =ᵐ[P] fun ω => ∫ β, mean f (g ω,Z β) ∂P := by
  have i := cut_integrable mg mz hi mf hf hb
  have im := mean_int i
  have mm : Measurable (mean f) :=
    measurable_const.mul mf.stronglyMeasurable.integral_prod_right'.measurable
  let k := fun ω => ∫ β, mean f (g ω,Z β) ∂P
  have km : Measurable[F s] k := by
    have h : Measurable (fun p : G × Ω => mean f (p.1,Z p.2)) :=
      mm.comp (measurable_fst.prodMk (mz.comp measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable.comp mg
  have ik : Integrable k P := by
    apply (integrable_const (μ:=P) C).mono'
      (km.mono (F.le s) le_rfl).aestronglyMeasurable
    filter_upwards [hb] with ω wh
    have hn : 0 ≤ k ω := integral_nonneg fun _ =>
      mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (integral_nonneg fun _ => hf _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact wh.2.2
  have e : k =ᵐ[P] P[mean (atCutField f Z g) | F s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (F.le s) im
      (fun _ _ _ => ik.integrableOn)
      (fun _ ha _ => (cut_section mg mz hi ha mm im).symm) km.aestronglyMeasurable
  exact ⟨i,e.symm⟩

end DotCM.Mix
#check @DotCM.Mix.cut_law
#print axioms DotCM.Mix.cut_law
#check @DotCM.Mix.cut_section
#print axioms DotCM.Mix.cut_section
#check @DotCM.Mix.cut_integrable
#print axioms DotCM.Mix.cut_integrable
#check @DotCM.Mix.cut_expectation
#print axioms DotCM.Mix.cut_expectation

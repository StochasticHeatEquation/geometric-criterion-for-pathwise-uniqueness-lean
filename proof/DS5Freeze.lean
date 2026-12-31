import DS5Results

/-! Freeze an arbitrary time-zero start while keeping the original future
    law. This argument does not need regular conditional probabilities or
    a simultaneous almost sure statement across all initial measures. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Freeze
set_option maxHeartbeats 380000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Ξ : Type*} [MeasurableSpace Ξ] {Z : Ω → Ξ}
  {g : Ω → FiniteMeasure ℝ} {A : Set Ω}

theorem slice_law (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet[F 0] A) :
    MeasurePreserving (fun ω => (g ω,Z ω)) (P.restrict A)
      (((P.restrict A).map g).prod (P.map Z)) := by
  have m1 := mg.mono (F.le 0) le_rfl
  have m2 := m1.prodMk mz
  refine ⟨m2,(Measure.prod_eq ?_).symm⟩
  intro s t hs ht
  rw [Measure.map_apply m2 (hs.prod ht),Measure.map_apply m1 hs,Measure.map_apply mz ht,
    Measure.restrict_apply' (F.le 0 A ha),Measure.restrict_apply' (F.le 0 A ha)]
  have e : (fun ω => (g ω,Z ω)) ⁻¹' (s ×ˢ t) ∩ A = (g ⁻¹' s ∩ A) ∩ (Z ⁻¹' t) := by
    ext ω
    exact and_right_comm
  rw [e]
  exact (Indep_iff _ _ _).mp hi _ _ ((mg hs).inter ha) ⟨t,ht,rfl⟩

theorem fresh_section (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (ha : MeasurableSet[F 0] A) {r : FiniteMeasure ℝ × Ξ → ℝ} (mr : Measurable r)
    (ir : Integrable (fun ω => r (g ω,Z ω)) P) :
    (∫ ω in A, r (g ω,Z ω) ∂P) = ∫ ω in A, ∫ β, r (g ω,Z β) ∂P ∂P := by
  have h := slice_law mg mz hi ha
  have g1 : MeasurePreserving g (P.restrict A) ((P.restrict A).map g) :=
    ⟨mg.mono (F.le 0) le_rfl,rfl⟩
  have g2 : MeasurePreserving Z P (P.map Z) := ⟨mz,rfl⟩
  have k := g1.prod g2
  have i : Integrable (fun p : Ω × Ω => r (g p.1,Z p.2)) ((P.restrict A).prod P) :=
    (k.integrable_comp mr.aestronglyMeasurable).mpr
      ((h.integrable_comp mr.aestronglyMeasurable).mp ir.integrableOn)
  rw [← integral_map h.measurable.aemeasurable mr.aestronglyMeasurable,h.map_eq,← k.map_eq,
    integral_map k.measurable.aemeasurable mr.aestronglyMeasurable]
  exact integral_prod _ i

def freeze (f : (FiniteMeasure ℝ × Ξ) × XY → ℝ) (Z : Ω → Ξ)
    (x : FiniteMeasure ℝ) (p : Ω × XY) : ℝ := f ((x,Z p.1),p.2)
def diagonal (f : (FiniteMeasure ℝ × Ξ) × XY → ℝ) (Z : Ω → Ξ)
    (g : Ω → FiniteMeasure ℝ) (p : Ω × XY) : ℝ := f ((g p.1,Z p.1),p.2)

variable {f : (FiniteMeasure ℝ × Ξ) × XY → ℝ} {c C : ℝ}

def Averaged (P : Measure Ω) (u : Ω × XY → ℝ) (c C : ℝ) : Prop :=
  Integrable u (P.prod area) ∧ c ≤ (∫ ω, mean u ω ∂P) ∧ (∫ ω, mean u ω ∂P) ≤ C

theorem diagonal_int (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hb : ∀ᵐ ω ∂P, Averaged P (freeze f Z (g ω)) c C) :
    Integrable (diagonal f Z g) (P.prod area) := by
  have g1 : MeasurePreserving g P (P.map g) := ⟨mg.mono (F.le 0) le_rfl,rfl⟩
  have g2 : MeasurePreserving Z P (P.map Z) := ⟨mz,rfl⟩
  have h := slice_law mg mz hi MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  have i := MeasurePreserving.id area
  apply ((h.prod i).integrable_comp mf.aestronglyMeasurable).mpr
  apply (((g1.prod g2).prod i).integrable_comp mf.aestronglyMeasurable).mp
  let B := fun p : Ω × Ω × XY => freeze f Z (g p.1) p.2
  have mb : Measurable B := mf.comp (((g1.measurable.comp measurable_fst).prodMk
    (mz.comp measurable_snd.fst)).prodMk measurable_snd.snd)
  refine ((measurePreserving_prodAssoc P P area).integrable_comp mb.aestronglyMeasurable).mpr ?_
  · refine (integrable_prod_iff mb.aestronglyMeasurable).mpr ⟨hb.mono (fun ω hω => hω.1),?_⟩
    apply (integrable_const (μ:=P) (C/8)).mono'
      mb.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have e : (fun x => ‖B (ω,x)‖) = freeze f Z (g ω) :=
      funext fun x => (Real.norm_eq_abs _).trans (abs_of_nonneg (hf _))
    rw [e,integral_prod _ hw.1]
    have b := hw.2.2
    simp only [mean,integral_const_mul] at b
    linarith only [b]


#print axioms slice_law
#print axioms fresh_section
#print axioms diagonal_int
end DS5.Freeze

import DS5Stable
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Conditional Fubini without requiring a jointly chosen version of the
    conditional expectations indexed by space-time. -/
noncomputable section
open MeasureTheory Set Filter Real Unified Unified.Stable DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 1800000

theorem area_mass : area.real univ = (1:ℝ)/8 := by
  have et : tv.real univ = (1:ℝ)/4 := by
    rw [tv,measureReal_def,Measure.restrict_apply_univ,time_mass]
    change volume.real (Icc (1/4:ℝ) (1/2)) = _
    rw [Real.volume_real_Icc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)]
    norm_num
  have ex : xv.real univ = (1:ℝ)/2 := by
    rw [xv,measureReal_def,Measure.restrict_apply_univ]
    change volume.real (Icc (-(1/4):ℝ) (1/4)) = _
    rw [Real.volume_real_Icc_of_le (by norm_num : (-(1/4):ℝ) ≤ 1/4)]
    norm_num
  have he : (univ : Set XY) = (univ : Set ℝ≥0) ×ˢ (univ : Set ℝ) := by ext; simp
  rw [area,he,measureReal_prod_prod,et,ex]
  norm_num

theorem area_mem : ∀ᵐ p ∂area, (p.1:ℝ) ∈ Icc (1/4:ℝ) (1/2) ∧ |p.2| ≤ 1/4 := by
  have e : area = (((volume : Measure ℝ).comap NNReal.toReal).prod volume).restrict
      (timeBox ×ˢ spaceBox) := Measure.prod_restrict _ _
  rw [e]
  have ht : MeasurableSet timeBox := measurable_coe_nnreal_real measurableSet_Icc
  have hx : MeasurableSet spaceBox := measurableSet_Icc
  filter_upwards [ae_restrict_mem (ht.prod hx)] with p hp
  exact ⟨hp.1,abs_le.mpr hp.2⟩

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Set Ω} {f : Ω × XY → ℝ} {c C : ℝ}

def Sections (P : Measure Ω) (G : MeasurableSpace Ω) (f : Ω × XY → ℝ) (c C : ℝ) : Prop :=
  ∀ᵐ p ∂area, Integrable (fun ω => f (ω,p)) P ∧
    ∀ᵐ ω ∂P, c ≤ P[(fun x => f (x,p)) | G] ω ∧ P[(fun x => f (x,p)) | G] ω ≤ C

theorem section_int (hm : G ≤ m) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : Sections P G f c C) : Integrable f (P.prod area) := by
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
    ⟨h.mono fun _ a => a.1,?_⟩
  apply (integrable_const (μ:=area) C).mono'
    hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have e : (fun ω => ‖f (ω,p)‖) = (fun ω => f (ω,p)) :=
    funext fun ω => (Real.norm_eq_abs _).trans (abs_of_nonneg (hn _))
  rw [e,← integral_condExp (μ:=P) hm]
  have b := integral_mono_ae (μ:=P) (f:=P[(fun x => f (x,p)) | G]) integrable_condExp (integrable_const C)
    (hp.2.mono fun _ hw => hw.2)
  simpa only [integral_const,probReal_univ,one_smul] using b

theorem compare_ae (hm : G ≤ m) {X Y : Ω → ℝ}
    (mx : StronglyMeasurable[G] X) (my : StronglyMeasurable[G] Y)
    (ix : Integrable X P) (iy : Integrable Y P)
    (test : ∀ s, MeasurableSet[G] s → (∫ ω in s, X ω ∂P) ≤ ∫ ω in s, Y ω ∂P) :
    X ≤ᵐ[P] Y := by
  apply ae_of_ae_trim hm
  refine ae_le_of_forall_setIntegral_le (ix.trim hm mx) (iy.trim hm my) ?_
  intro s hs _
  rw [← setIntegral_trim hm mx hs,← setIntegral_trim hm my hs]
  exact test s hs

theorem section_tests (hm : G ≤ m) (h : Sections P G f c C) (hi : Integrable f (P.prod area))
    (ha : MeasurableSet[G] A) :
    (∫ _ in A, c ∂P) ≤ (∫ ω in A, P[mean f | G] ω ∂P) ∧
    (∫ ω in A, P[mean f | G] ω ∂P) ≤ ∫ _ in A, C ∂P := by
  have ir : Integrable f ((P.restrict A).prod area) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.integrableOn
  have hsec : ∀ᵐ p ∂area, (∫ _ in A, c ∂P) ≤ (∫ ω in A, f (ω,p) ∂P) ∧
      (∫ ω in A, f (ω,p) ∂P) ≤ ∫ _ in A, C ∂P := by
    filter_upwards [h] with p hp
    rw [← setIntegral_condExp hm hp.1 ha]
    exact ⟨integral_mono_ae (integrable_const c) integrable_condExp.integrableOn
        (ae_restrict_of_ae (hp.2.mono fun _ a => a.1)),
      integral_mono_ae integrable_condExp.integrableOn (integrable_const C)
        (ae_restrict_of_ae (hp.2.mono fun _ a => a.2))⟩
  have lo := integral_mono_ae (integrable_const (∫ _ in A, c ∂P))
    ir.integral_prod_right (hsec.mono fun _ a => a.1)
  have up := integral_mono_ae ir.integral_prod_right
    (integrable_const (∫ _ in A, C ∂P)) (hsec.mono fun _ a => a.2)
  rw [integral_const,area_mass,smul_eq_mul] at lo up
  rw [setIntegral_condExp hm (mean_int hi) ha]
  unfold mean
  rw [integral_const_mul,
    integral_integral_swap (f:=fun ω p => f (ω,p)) ir]
  constructor <;> linarith only [lo,up]

theorem mean_bounds (hm : G ≤ m) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : Sections P G f c C) :
    Integrable f (P.prod area) ∧ ∀ᵐ ω ∂P, c ≤ P[mean f | G] ω ∧ P[mean f | G] ω ≤ C := by
  have hi := section_int hm hf hn h
  refine ⟨hi,?_⟩
  have l : (fun _ : Ω => c) ≤ᵐ[P] P[mean f | G] :=
    compare_ae hm stronglyMeasurable_const stronglyMeasurable_condExp
      (integrable_const _) integrable_condExp (fun _ hs => (section_tests hm h hi hs).1)
  have r : P[mean f | G] ≤ᵐ[P] (fun _ : Ω => C) :=
    compare_ae hm stronglyMeasurable_condExp stronglyMeasurable_const
      integrable_condExp (integrable_const _) (fun _ hs => (section_tests hm h hi hs).2)
  exact l.and r

variable {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
theorem field_meas (hu : Paths.PredictableField F.predictable u) : Measurable (fld u) := by
  have h := (predict hu).measurable
  exact h.comp (show Measurable (fun p : Ω × XY => (p.1,p.2.1,p.2.2,(0:ℝ))) by fun_prop)

theorem field_bounds {q H : ℝ} (hu : Paths.PredictableField F.predictable u)
    (hc : Sections P (F 0) (fld u) c C)
    (hh : Sections P (F 0) (fun x => (fld u x)^q) 0 H) :
    FieldBounds P F u q (c/8) H := by
  have hn : ∀ x, 0 ≤ fld u x := fun x => (u x.2.1 x.1 x.2.2).coe_nonneg
  obtain ⟨i,h⟩ := mean_bounds (F.le 0) (field_meas hu) hn hc
  obtain ⟨j,h'⟩ := mean_bounds (F.le 0) ((field_meas hu).pow_const q)
    (fun x => rpow_nonneg (hn x) q) hh
  exact ⟨i,j,h.mono fun _ hx => by linarith [hx.1],h'.mono fun _ hx => hx.2⟩

#print axioms area_mass
#print axioms section_int
#print axioms section_tests
#print axioms mean_bounds
#print axioms field_bounds
end DS5.Box

import DS5PhysicalArea

/-! The mean comes from the original weak density; no terminal pole
    identification is needed for a space-time integrated assertion. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open ClockRoot HeatStart ShortInput05
namespace DS5.Physical
set_option maxHeartbeats 1250000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u b : Paths.Field Ω}
  {a γ x D q L : ℝ} {δ t : ℝ≥0} {d : ClockRoot.Driver P F a} {c : Scheme a}
  {A : Restrict.Reader} {M : ℝ≥0∞} {J N : ℝ≥0 → Ω → Conv.Space}

open DS5.Box DS5.Moments DS5.Freeze
variable [F.IsComplete P] [F.IsRightContinuous] {l H : ℝ}

theorem power_mean (h : SchemePath d c γ μ X u) (hμ : μ ∈ Local18.box L)
    (hq : 1 ≤ q) (hq' : q < a) :
    Averaged P (fun p => (fld u p)^q) 0 (8 * (upper a γ q L).toReal) := by
  have had := path_range h
  have hu := (inputs h).2.2.2.predictable
  have hq0 := zero_lt_one.trans_le hq
  have hf := (field_meas hu).pow_const q
  have ht := upper_fin had hq0 hq' L
  let f := fun p => (fld u p)^q
  have hn : 0 ≤ᵐ[P.prod area] f :=
    ae_of_all _ fun p => Real.rpow_nonneg (show 0 ≤ fld u p from NNReal.coe_nonneg _) _
  have hp : (∫⁻ p, ENNReal.ofReal (f p) ∂P.prod area) ≤ upper a γ q L := by
    rw [lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono (box_q hu hq0 (hq'.le.trans had.upper))).trans ?_
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith [had.upper])
      (measure_ne_top area _)),lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (half_pos hq0).le (by finiteness))]
    exact mul_le_mul_left (mul_le_mul_right (thermal h hμ hq hq') _) _
  have hi : Integrable f (P.prod area) :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (hp.trans_lt ht.lt_top)⟩
  refine ⟨hi,?_⟩
  change 0 ≤ (∫ ω, mean f ω ∂P) ∧ _
  rw [DS5.Freeze.average_eq hi,integral_eq_lintegral_of_nonneg_ae hn hi.1]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht hp) (by norm_num)⟩

def HeatBox (L l H : ℝ) : Prop :=
  ∀ μ : FiniteMeasure ℝ, μ ∈ Local18.box L → ∀ t ∈ Icc (1/4:ℝ) (1/2), ∀ y : ℝ,
    |y| ≤ 1/4 → l ≤ evolve μ t y ∧ evolve μ t y ≤ H

theorem mean_slices (h : SchemePath d c γ μ X u) (hμ : μ ∈ Local18.box L)
    (heat : HeatBox L l H) :
    ∀ᵐ p ∂area, Integrable (fun ω => fld u (ω,p)) P ∧
      l ≤ (∫ ω, fld u (ω,p) ∂P) ∧ (∫ ω, fld u (ω,p) ∂P) ≤ H := by
  have hm := (regularized_bounds h le_rfl).1.heat.field 1
  rw [← RegularizedBounds.window] at hm
  have hv : QuasiMeasurePreserving embed area (Clock.spaceTime 1) :=
    ⟨embed_meas.aemeasurable,Measure.absolutelyContinuous_of_le embed_le⟩
  filter_upwards [area_mem,hv.ae hm] with p hp hh
  change Integrable (fun ω => (u ((p.1:ℝ).toNNReal) ω p.2 : ℝ)) P ∧
    (∫ ω, (u ((p.1:ℝ).toNNReal) ω p.2 : ℝ) ∂P) = evolve μ p.1 p.2 at hh
  rw [Real.toNNReal_coe] at hh
  unfold fld
  rw [hh.2]
  exact ⟨hh.1,heat μ hμ _ hp.1 _ hp.2⟩

theorem first_mean (h : SchemePath d c γ μ X u) (hμ : μ ∈ Local18.box L)
    (heat : HeatBox L l H) :
    Averaged P (fld u) l H := by
  have ha := mean_slices h hμ heat
  have hf := field_meas (inputs h).2.2.2.predictable
  have hi : Integrable (fld u) (P.prod area) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨ha.mono fun _ a => a.1,?_⟩
    apply (integrable_const (μ:=area) H).mono'
      hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [ha] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have e : (fun ω => ‖fld u (ω,p)‖) = (fun ω => fld u (ω,p)) :=
      funext fun ω => Real.norm_of_nonneg (NNReal.coe_nonneg _)
    rw [e]
    exact hp.2.2
  refine ⟨hi,?_⟩
  rw [DS5.Freeze.average_eq hi,integral_prod_symm _ hi]
  have hl := integral_mono_ae (μ:=area) (integrable_const l) hi.integral_prod_right
    (ha.mono fun _ hh => hh.2.1)
  have hh := integral_mono_ae (μ:=area) hi.integral_prod_right (integrable_const H)
    (ha.mono fun _ hh => hh.2.2)
  rw [integral_const,area_mass,smul_eq_mul] at hl hh
  constructor <;> linarith only [hl,hh]

theorem from_frozen {E : Type} [MeasurableSpace E] {Z : Ω → E}
    {V : Paths.Field (FiniteMeasure ℝ × E)} {g : Ω → FiniteMeasure ℝ}
    (heat : HeatBox L l H) (hq : 1 ≤ q) (hq' : q < a)
    (mz : Measurable Z) (hi : ProbabilityTheory.Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (mv : Measurable (fld V)) (mg : Measurable[F 0] g) (hb : ∀ᵐ ω ∂P, g ω ∈ Local18.box L)
    (hx : ∀ x ∈ Local18.box L, ∃ Y,
      SchemePath d c γ x Y (rule V (fun _ => x) Z)) :
    FieldBounds P F (rule V g Z) q (l/8) (8 * (upper a γ q L).toReal) := by
  have nn (p : (FiniteMeasure ℝ × E) × XY) : 0 ≤ fld V p :=
    (V p.2.1 p.1 p.2.2).coe_nonneg
  obtain ⟨i,k⟩ := diagonal_cond mg mz hi mv nn (c:=l) (C:=H)
    (by
      filter_upwards [hb] with ω hω
      obtain ⟨Y,hY⟩ := hx _ hω
      exact first_mean hY hω heat)
  obtain ⟨j,v⟩ := diagonal_cond mg mz hi (mv.pow_const q)
    (fun x => Real.rpow_nonneg (nn x) q) (c:=0) (C:=8 * (upper a γ q L).toReal)
    (by
      filter_upwards [hb] with ω hω
      obtain ⟨Y,hY⟩ := hx _ hω
      exact power_mean hY hω hq hq')
  refine ⟨i,j,?_,v.mono (fun _ h => h.2)⟩
  rw [show 8*(l/8) = l by ring]
  exact k.mono (fun _ h => h.1)

#print axioms power_mean
#print axioms first_mean
#print axioms from_frozen
end DS5.Physical

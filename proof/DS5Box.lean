import DS5Early
import DS5Bill
import Mathlib.MeasureTheory.Integral.Prod

/-! Disintegrate the actual intensity on B × I. Neither the spatial law nor
    the arrival density is changed when the lower-half mark test is inserted. -/
noncomputable section
open MeasureTheory Set Filter Unified Unified.Stable DS5.Marks DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 1400000

abbrev XY := ℝ≥0 × ℝ
def tv := ((volume : Measure ℝ).comap NNReal.toReal).restrict timeBox
def xv := (volume : Measure ℝ).restrict spaceBox
def area : Measure XY := tv.prod xv
def bandLaw (a : Index) (ε : ℝ) := (marks a).restrict (DS5.Marks.band ε)
def law (a : Index) (ε : ℝ) := (intensity a).restrict (markBox a ε).carrier
def rate (a : Index) (ε : ℝ) := (intensity a).real (markBox a ε).carrier

instance finite_tv : IsFiniteMeasure tv :=
  isFiniteMeasure_restrict.mpr (by rw [time_mass]; exact measure_Icc_lt_top.ne)
instance finite_xv : IsFiniteMeasure xv :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
instance finite_area : IsFiniteMeasure area := by unfold area; infer_instance
instance finite_band (a : Index) (ε : ℝ) : IsFiniteMeasure (bandLaw a ε) :=
  isFiniteMeasure_restrict.mpr (band_finite a ε)
instance finite_law (a : Index) (ε : ℝ) : IsFiniteMeasure (law a ε) :=
  isFiniteMeasure_restrict.mpr (markBox a ε).finite

variable (a : Index) (ε : ℝ)
theorem law_mass : (law a ε).real univ = rate a ε := by
  rw [law,measureReal_def,Measure.restrict_apply_univ] <;> rfl

theorem law_eq : law a ε = tv.prod (xv.prod (bandLaw a ε)) := by
  unfold law tv xv bandLaw
  rw [Measure.prod_restrict,Measure.prod_restrict] <;> rfl

theorem assoc :
    MeasurePreserving (MeasurableEquiv.prodAssoc : XY × ℝ ≃ᵐ Point)
      (area.prod (bandLaw a ε)) (law a ε) := by
  rw [law_eq]
  exact measurePreserving_prodAssoc tv xv (bandLaw a ε)

theorem rate_pos {ε : ℝ} (he : 0 < ε) : 0 < rate a ε := by
  rw [rate,mark_rate]
  exact div_pos (band_mass_pos a he) (by norm_num)

theorem window_end (p : Point) (hp : p ∈ (markBox a ε).carrier) :
    p.1 ≤ (1/2:ℝ≥0) := by
  apply NNReal.coe_le_coe.mp
  push_cast
  exact hp.1.2

def lower := {z : ℝ | cdf a ε z < 1/2}
theorem lower_meas : MeasurableSet (lower a ε) := (cdf_meas a ε) measurableSet_Iio

def lowFlag := (lower a ε).indicator (fun _ => (1:ℝ))

theorem low_mass {ε : ℝ} (he : 0 < ε) :
    (∫ z, lowFlag a ε z ∂bandLaw a ε) = (marks a).real (DS5.Marks.band ε) / 2 := by
  rw [lowFlag,integral_indicator (lower_meas a ε),setIntegral_const,smul_eq_mul,mul_one,
    bandLaw,measureReal_restrict_apply (lower_meas a ε),inter_comm]
  exact lower_half a he

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

def lifted (g : Ω × XY → ℝ) (x : Ω × Point) := g (x.1,x.2.1,x.2.2.1)
def fld (u : Paths.Field Ω) (x : Ω × XY) := (u x.2.1 x.1 x.2.2 : ℝ)
def mean (g : Ω × XY → ℝ) (ω : Ω) := 8 * ∫ p, g (ω,p) ∂area

theorem predict {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (lifted (fld u)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact measurable_coe_nnreal_real.comp
    (Measurable.comp hu (measurable_fst.prodMk measurable_snd.fst))

theorem lift_int {g : Ω × XY → ℝ} (hg : Measurable (lifted g))
    (hi : Integrable g (P.prod area)) : Integrable (lifted g) (P.prod (law a ε)) := by
  have hm := (MeasurePreserving.id P).prod (assoc a ε)
  apply (hm.integrable_comp hg.aestronglyMeasurable).mp
  have ha := measurePreserving_prodAssoc P area (bandLaw a ε)
  apply (ha.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp
  change Integrable (fun x : (Ω × XY) × ℝ => g x.1) ((P.prod area).prod (bandLaw a ε))
  simpa only [mul_one] using hi.mul_prod
    (show Integrable (fun _ : ℝ => (1:ℝ)) (bandLaw a ε) from integrable_const _)

theorem mean_int {g : Ω × XY → ℝ} (hi : Integrable g (P.prod area)) :
    Integrable (mean g) P := hi.integral_prod_left.const_mul _

theorem full_read (g : Ω × XY → ℝ) (ω : Ω) :
    (∫ p, lifted g (ω,p) ∂law a ε) = rate a ε * mean g ω := by
  rw [← (assoc a ε).integral_comp' (fun p => lifted g (ω,p))]
  have h := integral_prod_mul (μ:=area) (ν:=bandLaw a ε)
    (fun p => g (ω,p)) (fun _ => (1:ℝ))
  simp only [mul_one,bandLaw,setIntegral_const,smul_eq_mul] at h
  change (∫ p : XY × ℝ, g (ω,p.1) ∂area.prod ((marks a).restrict (DS5.Marks.band ε))) = _
  rw [h,rate,mark_rate,mean]
  ring

theorem half_read {ε : ℝ} (he : 0 < ε) (g : Ω × XY → ℝ) (ω : Ω) :
    (∫ p, lifted g (ω,p) * lowFlag a ε p.2.2 ∂law a ε) =
      (rate a ε / 2) * mean g ω := by
  rw [← (assoc a ε).integral_comp' (fun p => lifted g (ω,p) * lowFlag a ε p.2.2)]
  change (∫ p : XY × ℝ, g (ω,p.1) * lowFlag a ε p.2 ∂area.prod (bandLaw a ε)) = _
  rw [integral_prod_mul (μ:=area) (ν:=bandLaw a ε) (fun p => g (ω,p)) (lowFlag a ε),low_mass a he,rate,mark_rate,mean]
  ring

theorem half_int {ε : ℝ} {g : Ω × XY → ℝ} {ω : Ω}
    (hi : Integrable (fun p => lifted g (ω,p)) (law a ε)) :
    Integrable (fun p => lifted g (ω,p) * lowFlag a ε p.2.2) (law a ε) := by
  have h := hi.indicator (measurable_snd.snd (lower_meas a ε))
  convert h using 1
  funext p
  by_cases h : p.2.2 ∈ lower a ε <;> simp [lowFlag,h]

#print axioms assoc
#print axioms window_end
#print axioms predict
#print axioms lift_int
#print axioms full_read
#print axioms half_read
end DS5.Box

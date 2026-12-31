import GaussianBridge
import Unified.Theory12.StoppedLimit

/-! Lebesgue differentiation of L²-valued rows. There is no assumption
that the probability space is standard Borel or countably generated. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open Past (Plane center radius radius_pos center_close)
open Unified.Theory12 (lp_square)

def patch (n : ℕ) (p : Plane) := closedBall (center n p) (radius n)
def mean (n : ℕ) (p : Plane) (f : Plane → ℝ) :=
  (volume.real (patch n p))⁻¹ * ∫ q in patch n p, f q

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
    {K : Plane × Z → ℝ}

theorem ball_lift (hm : Measurable K)
    (hi : Integrable (fun q => K q ^ 2) (volume.prod ν)) :
    ∃ U : Plane × Z → ℝ, Measurable U ∧
      (∀ p, MemLp (fun z => U (p,z)) 2 ν) ∧
      (∀ᵐ p ∂volume, ∀ z, U (p,z) = K (p,z)) := by
  classical
  let s := toMeasurable volume {p : Plane | ¬ Integrable (fun z => K (p,z)^2) ν}
  have h : ∀ᵐ p ∂volume, p ∉ s := by
    rw [ae_iff]
    simpa [s] using
      (show volume {p : Plane | ¬ Integrable (fun z => K (p,z)^2) ν} = 0 from hi.prod_right_ae)
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  refine ⟨fun q => if q.1 ∈ s then 0 else K q,
    Measurable.ite (hs.preimage measurable_fst) measurable_const hm, ?_,
    h.mono (fun p hp z => ite_eq_right hp)⟩
  intro p
  by_cases hp : p ∈ s
  · simp [hp]
  have hh : Integrable (fun z => K (p,z)^2) ν := by
    by_contra hf
    exact hp (subset_toMeasurable volume _ hf)
  simp only [ite_eq_right hp]
  exact (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_left).aestronglyMeasurable).mpr hh

theorem mean_rows (hm : Measurable K)
    (hi : Integrable (fun q => K q ^ 2) (volume.prod ν)) :
    (∀ n p, MemLp (fun z => mean n p (fun q => K (q,z))) 2 ν) ∧
    ∀ᵐ p ∂volume, Tendsto
      (fun n => ∫ z, (mean n p (fun q => K (q,z)) - K (p,z))^2 ∂ν) atTop (𝓝 0) := by
  obtain ⟨U,hu,iu,he⟩ := ball_lift hm hi
  let J (p) := (iu p).toLp _
  have hs : StronglyMeasurable J := Parametric.sections hu iu
  have je (p) : J p =ᵐ[ν] fun z => U (p,z) := (iu p).coeFn_toLp
  have ji : MemLp J 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
    refine hi.integral_prod_left.congr ?_
    filter_upwards [he] with p hp
    rw [lp_square]
    exact integral_congr_ae (by
      filter_upwards [je p] with z hz
      simp [hz,hp])
  have hj (n p) : IntegrableOn J (patch n p) volume := by
    let : IsFiniteMeasure (volume.restrict (patch n p)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact (ji.restrict _).integrable one_le_two
  let A (n p) := (volume.real (patch n p))⁻¹ • ∫ q in patch n p, J q
  have ha (n p) : A n p =ᵐ[ν] fun z => mean n p (fun q => K (q,z)) := by
    have h := Parametric.integral_ae (hj n p) hu (fun q => (je q).symm)
    filter_upwards [Lp.coeFn_smul (volume.real (patch n p))⁻¹ (∫ q in patch n p, J q), h]
      with z hz hu'
    have heq : (∫ q in patch n p, U (q,z)) = (∫ q in patch n p, K (q,z)) :=
      integral_congr_ae (ae_restrict_of_ae (he.mono fun q hq => hq z))
    simp only [A,hz,Pi.smul_apply,smul_eq_mul,mean,← hu',heq]
  refine ⟨fun n p => (Lp.memLp (A n p)).ae_eq (ha n p),?_⟩
  have hd := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    (ji.locallyIntegrable (by norm_num)) 3
  have ht : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall radius_pos⟩
  filter_upwards [he,hd] with p hp h
  have hl := h (fun n => center n p) radius ht (Eventually.of_forall fun n => center_close n p)
  simp_rw [setAverage_eq] at hl
  have h' : Tendsto (fun n => ‖A n p - J p‖^2) atTop (𝓝 0) := by
    simpa using ((show Tendsto (fun n => A n p) atTop (𝓝 (J p)) from hl).sub_const (J p)).norm.pow 2
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  rw [lp_square]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (A n p) (J p),ha n p,je p] with z hz ha' hj'
  simp only [hz,Pi.sub_apply,ha',hj',hp]

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.mean_rows
#print axioms Unified.Local20.DC30.mean_rows

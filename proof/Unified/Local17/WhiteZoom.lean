import Unified.Local17.WhiteCoordinates

/-! Construct the transformed white noise on the original probability
space. The future sigma field includes joint, overlapping observations. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

variable [IsProbabilityMeasure P]

theorem window_past (hT : 0 < T) (x : ℝ) {t : ℝ≥0} {A : NoiseSet}
    (h : ∀ p ∈ A.carrier, p.1 ≤ (t:ℝ)) :
    ∀ p ∈ (window hT x A).carrier, p.1 ≤ ((T*t:ℝ≥0):ℝ) := by
  intro p hp
  rw [NNReal.coe_mul,mul_comm]
  exact (div_le_iff₀ (NNReal.coe_pos.mpr hT)).mp (h (coords T x p) hp)

theorem window_future (hT : 0 < T) (x : ℝ) {t : ℝ≥0} {A : NoiseSet}
    (h : ∀ p ∈ A.carrier, (t:ℝ) < p.1) :
    ∀ p ∈ (window hT x A).carrier, ((T*t:ℝ≥0):ℝ) < p.1 := by
  intro p hp
  rw [NNReal.coe_mul,mul_comm]
  exact (lt_div_iff₀ (NNReal.coe_pos.mpr hT)).mp (h (coords T x p) hp)

def noise (W : WhiteNoise P F) (hT : 0 < T) (x : ℝ) : WhiteNoise P (changed F hT) where
  value A w := factor T * W.value (window hT x A) w
  measurable A := measurable_const.mul (W.measurable _)
  gaussian n A c := by
    obtain ⟨v,hv,h⟩ := W.gaussian n (fun i => window hT x (A i)) (fun i => c i * factor T)
    refine ⟨v,hv.trans ?_,?_⟩
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← covariance hT x (A i) (A j)]
      ring
    · simpa only [mul_assoc] using h
  past t A h := measurable_const.mul (W.past (T*t) _ (window_past hT x h))
  future t := by
    refine indep_of_indep_of_le (W.future (T*t)) le_rfl ?_
    unfold futureNoise
    refine iSup_le fun A => ?_
    let B : {B : NoiseSet // ∀ p ∈ B.carrier, ((T*t:ℝ≥0):ℝ) < p.1} :=
      ⟨_,window_future hT x A.property⟩
    refine le_trans ?_ (le_iSup _ B)
    exact (measurable_const.mul (Measurable.of_comap_le le_rfl)).comap_le

theorem driver_value (W : WhiteNoise P F) (hT : 0 < T) (x : ℝ) (A : NoiseSet) (w : Ω) :
    Gaussian.driver (noise W hT x) A w =
      (T:ℝ)^(-(3:ℝ)/4) * Gaussian.driver W (window hT x A) w := by
  exact mul_left_comm _ _ _

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.window_past
#print axioms Unified.Local17.Zoom.window_past
#check Unified.Local17.Zoom.window_future
#print axioms Unified.Local17.Zoom.window_future
#check Unified.Local17.Zoom.noise
#print axioms Unified.Local17.Zoom.noise
#check Unified.Local17.Zoom.driver_value
#print axioms Unified.Local17.Zoom.driver_value

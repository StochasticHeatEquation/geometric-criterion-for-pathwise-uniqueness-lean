import StageLimit

/- Disintegrate at the deterministic cut inside the original filtration.
The heat and test integrability and regularity of the conditional
states are consequences of the path and conditional heat identities. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α T h k : ℝ} {μ : FM} {Φ : FM → ℝ} {K : Kernel FM FM}

omit [IsProbabilityMeasure P] in
theorem cutMarginal (tr : Shift.Transition P F X (h/2).toNNReal K) (hh : 0 < h)
    (hs : h ≤ T/2) :
    P.map (X (T-h/2).toNNReal) = (P.map (X (T-h).toNNReal)).bind K := by
  have e : (T-h/2).toNNReal = (T-h).toNNReal + (h/2).toNNReal := by
    rw [show T-h/2 = T-h+h/2 by ring, Real.toNNReal_add (by linarith) (by positivity)]
  have d := tr (τ:=fun _ => (T-h).toNNReal) (isStoppingTime_const F _) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at d
  rw [e]
  exact d

theorem cutRegular (path : Paths.PathData P F α μ X u)
    (tr : Shift.Transition P F X (h/2).toNNReal K) (hh : 0 < h) (hs : h ≤ T/2) :
    ∀ᵐ w ∂P, ∀ᵐ ν ∂K (X (T-h).toNNReal w), ν ∈ Shift.regularMeasures := by
  have g : ∀ᵐ ν ∂P.map (X (T-h/2).toNNReal), ν ∈ Shift.regularMeasures :=
    stateRegular path (Real.toNNReal_pos.mpr (by linarith))
  rw [cutMarginal tr hh hs] at g
  exact ae_of_ae_map path.adapted.measurable.aemeasurable
    (Measure.ae_ae_of_ae_bind K.measurable.aemeasurable g)

theorem cutProjection (ad : Adapted F X) (tr : Shift.Transition P F X (h/2).toNNReal K)
    (hh : 0 < h) (hs : h ≤ T/2) {f : FM → ℝ} (mf : Measurable f)
    (i : Integrable (fun w => f (X (T-h/2).toNNReal w)) P) :
    ∀ᵐ w ∂P, Integrable f (K (X (T-h).toNNReal w)) ∧
      P[fun z => f (X (T-h/2).toNNReal z) | F (T-h).toNNReal] w =
        ∫ ν, f ν ∂K (X (T-h).toNNReal w) := by
  have a : Measurable (X (T-h/2).toNNReal) := ad.measurable
  have b : Measurable (X (T-h).toNNReal) := ad.measurable
  have j : Integrable f (P.map (X (T-h/2).toNNReal)) :=
    (integrable_map_measure mf.aestronglyMeasurable a.aemeasurable).mpr i
  rw [cutMarginal tr hh hs] at j
  have ja : ∀ᵐ ν ∂P.map (X (T-h).toNNReal), Integrable f (K ν) :=
    ((Measure.integrable_comp_iff j.1).mp j).1
  refine (ae_of_ae_map b.aemeasurable ja).and ?_
  rw [show T-h/2 = T-h+h/2 by ring] at i ⊢
  exact futureProjection ad (by linarith) (by positivity) tr mf i

theorem zoomObservation (ad : Adapted F X) (mean : backwardHeat P F X)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hs : h ≤ T/2) (k x : ℝ) :
    Integrable (atZoom wideTest X k (h/2) T x) P ∧ MemLp (atZoom Φ X k (h/2) T x) 2 P := by
  have m : Measurable (atZoom Φ X k (h/2) T x) :=
    mΦ.comp ((focusMeas _ _ _).comp ad.measurable)
  have a := (mean (T-h) (h/2) (h/2*128) x (by linarith) (by positivity) (by positivity)).1
  rw [show T-h+h/2 = T-h/2 by ring] at a
  have b : Integrable (atZoom wideTest X k (h/2) T x) P := by
    unfold atZoom wideTest
    simp_rw [rawZoomMean _ k x (by positivity : 0 < h/2) (by norm_num : (0:ℝ)<128)]
    exact a.const_mul _
  refine ⟨b,(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ?_⟩
  refine ((integrable_const (1:ℝ)).add b).mono' (m.pow_const _).aestronglyMeasurable ?_
  filter_upwards with w
  let ν := focus (h/2) k x (X (T-h/2).toNNReal w)
  change ‖Φ ν ^ 2‖ ≤ 1 + heatMoment ν 128
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [observableFourth dom ν,sq_nonneg (Φ ν ^ 2 - 1)]

end CriticalGeometry

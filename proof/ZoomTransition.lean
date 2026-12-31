import NormalizedHit

/- Normalize deterministic intervals through the one-state law. The
spectral operator acts on a single state at unit terminal time. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {u h k T D p : ℝ} {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ}

theorem focusCompose (hh : 0 < h) (hu : 0 < u) (k x : ℝ) (ν : FM) :
    focus (h/u) k 0 (focus u k x ν) = focus h k x ν := by
  apply Subtype.ext
  change zoomLaw (zoomLaw ν u k x) (h/u) k 0 = zoomLaw ν h k x
  let f (z : ℝ) := (z-x)/Real.sqrt u
  let g (z : ℝ) := (z-0)/Real.sqrt (h/u)
  have mg : Measurable g := by unfold g; fun_prop
  have mf : Measurable f := by unfold f; fun_prop
  have e : g ∘ f = fun z => (z-x)/Real.sqrt h := by
    ext z
    simp only [Function.comp_apply,g,f,sub_zero,Real.sqrt_div hh.le]
    field_simp
  change ENNReal.ofReal ((h/u)^(-k-1/2)) •
    (ENNReal.ofReal (u^(-k-1/2)) • (ν : Measure ℝ).map f).map g = _
  rw [Measure.map_smul _ mg.aemeasurable,Measure.map_map mg mf,e,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow (by positivity) hu.le,div_mul_cancel₀ _ hu.ne']
  rfl

noncomputable def unitQ (K : ℝ≥0 → Kernel FM FM) (k b : ℝ) (Φ : FM → ℝ) (μ : FM) :=
  ∫ ν, Φ (focus b k 0 ν) ∂K (1-b).toNNReal μ

theorem unitQMeas (K : ℝ≥0 → Kernel FM FM) (k b : ℝ) (mf : Measurable Φ) :
    Measurable (unitQ K k b Φ) :=
  (mf.comp (focusMeas _ _ _)).stronglyMeasurable.integral_kernel.measurable

theorem scaledRead (z : zoomKernel K k) (mf : Measurable Φ)
    (hh : 0 < h) (le : h ≤ u) (x : ℝ) (ν : FM) :
    (∫ η, Φ (focus h k x η) ∂K (u-h).toNNReal ν) = unitQ K k (h/u) Φ (focus u k x ν) := by
  have hu := hh.trans_le le
  have e := z u (u-h) x hu (sub_nonneg.mpr le) (sub_le_self _ hh.le) ν
  rw [sub_div,div_self hu.ne'] at e
  rw [unitQ,← e,integral_map (focusMeas u k x).aemeasurable
    (show Measurable (fun ν => Φ (focus (h/u) k 0 ν)) from mf.comp (focusMeas (h/u) k 0)).aestronglyMeasurable]
  simp_rw [focusCompose hh hu]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

theorem zoomConditional (ad : Adapted F X) (tr : ∀ d, Shift.Transition P F X d (K d))
    (z : zoomKernel K k) (mf : Measurable Φ) (hh : 0 < h) (le : h ≤ u)
    (ut : u ≤ T) (x : ℝ) (i : Integrable (atZoom Φ X k h T x) P) :
    P[atZoom Φ X k h T x | F (T-u).toNNReal] =ᵐ[P]
      atZoom (unitQ K k (h/u) Φ) X k u T x := by
  have e : T-u+(u-h) = T-h := by ring
  have cp := futureProjection ad (sub_nonneg.mpr ut) (sub_nonneg.mpr le)
    (tr _) (mf.comp (focusMeas h k x)) (by rw [e]; exact i)
  rw [e] at cp
  exact cp.trans (ae_of_all _ fun w => scaledRead z mf hh le x _)

theorem weightMeas (hd : 0 < D) (p : ℝ) : Measurable (powerWeight D p) :=
  ((heatMomentMeas hd).pow_const _).mul
    ((measurable_const.add (heatMomentMeas zero_lt_one)).pow_const _)

theorem weightObservation (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (hd : 0 < D) (hp : p ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (k T x : ℝ) : Integrable (atZoom (powerWeight D p) X k h T x) P := by
  let t := (T-h).toNNReal
  let Y (w : Ω) := focus h k x (X t w)
  have ym : Measurable Y := (focusMeas _ _ _).comp ad.measurable
  have i : Integrable (fun w => heatMoment (Y w) D) P := by
    have e (w) : heatMoment (Y w) D =
        h^(-k)*HeatStart.evolve (X t w) (h*D) x := rawZoomMean _ _ _ hh hd
    simp_rw [e]
    exact (deterministicRead ini mean t (mul_pos hh hd) x).1.const_mul _
  apply ((integrable_const (1:ℝ)).add i).mono'
    ((weightMeas hd p).comp ym).aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  change ‖powerWeight D p (Y w)‖ ≤ 1 + heatMoment (Y w) D
  have a := heatMomentNonneg (Y w) D
  have b := heatMomentNonneg (Y w) 1
  rw [powerWeight,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg a _)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right b) (by norm_num))).trans ?_
  rcases le_total (heatMoment (Y w) D) 1 with e|e
  · exact (Real.rpow_le_one a e hp.1).trans (le_add_of_nonneg_right a)
  exact ((Real.rpow_le_rpow_of_exponent_le e hp.2).trans_eq (Real.rpow_one _)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem dominatedObservation (ad : Adapted F X) (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (mean : backwardHeat P F X) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (hh : 0 < h) (k T x : ℝ) :
    Integrable (atZoom Φ X k h T x) P := by
  have i := weightObservation ad ini mean (by norm_num : (0:ℝ) < 128)
    (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hh k T x
  apply i.mono' (mf.comp ((focusMeas h k x).comp
    (ad.measurable (i:=(T-h).toNNReal)))).aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  have b := dom (focus h k x (X (T-h).toNNReal w))
  exact (Real.norm_of_nonneg b.1).le.trans b.2

end CriticalGeometry

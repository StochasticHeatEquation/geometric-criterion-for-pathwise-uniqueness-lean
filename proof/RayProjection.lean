import PredictableMean

/- Project the marked convolution against an extra heat kernel first.
The positive lag gives a uniform bound even at a terminal mark. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual SHEClosed.Actual.Driven
open scoped NNReal ENNReal
namespace CriticalGeometry
variable {A t d : ℝ} {σ : Measure Point} {g : Point → ℝ}

theorem futurePeak (ha : 0 < A) (ht : A ≤ t) (x : ℝ) :
    heatKernel t x ≤ heatKernel A 0 := by
  apply (heatKernel_le_at_zero (ha.trans_le ht) x).trans
  simp only [heatKernel, ite_eq_left (ha.trans_le ht), ite_eq_left ha, zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]
  apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity))

theorem shotProjection [IsFiniteMeasure σ] (past : ∀ᵐ z ∂σ, z ∈ earlier t)
    (mg : Measurable g) (pg : ∀ z, 0 ≤ g z) (ig : Integrable g σ) (ha : 0 < A) (x : ℝ) :
    Integrable (fun y => heatKernel A (x-y) * Limit.shot σ g t y) ∧
    (∫ y, heatKernel A (x-y) * Limit.shot σ g t y) =
       ∫ z, heatKernel (A+(t-z.1)) (x-z.2.1) * g z ∂σ := by
  let H (z : Point) (y : ℝ) :=
    heatKernel A (x-y) * (heatKernel (t-z.1) (y-z.2.1) * g z)
  have mh : Measurable (Function.uncurry H) := by
    have mk : Measurable (fun p : Point × ℝ => heatKernel (t-p.1.1) (p.2-p.1.2.1)) := by
      unfold heatKernel
      apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
      fun_prop
    exact ((continuous_heatKernel ha).comp (continuous_const.sub continuous_snd)).measurable.mul
      (mk.mul (mg.comp measurable_fst))
  have pos (z : Point) (y : ℝ) : 0 ≤ H z y :=
    mul_nonneg (heatKernel_nonneg _ _) (mul_nonneg (heatKernel_nonneg _ _) (pg z))
  have inner (z : Point) (h : z ∈ earlier t) :
      (∫ y, H z y) = heatKernel (A+(t-z.1)) (x-z.2.1) * g z := by
    simp only [H,← mul_assoc, integral_mul_const,integral_heatKernel_mul_heatKernel ha (sub_pos.mpr h.2)]
  have ii : Integrable (Function.uncurry H) (σ.prod volume) := by
    refine (integrable_prod_iff mh.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [past] with z hz
      change Integrable (H z)
      simp only [H,← mul_assoc]
      exact (integrable_heatKernel_mul_heatKernel ha (sub_pos.mpr hz.2) x z.2.1).mul_const _
    · refine (ig.const_mul (heatKernel A 0)).mono' mh.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
      filter_upwards [past] with z hz
      change ‖∫ y, ‖H z y‖‖ ≤ _
      simp_rw [Real.norm_of_nonneg (pos z _)]
      rw [inner z hz,Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (pg z))]
      exact mul_le_mul_of_nonneg_right (futurePeak ha (le_add_of_nonneg_right
        (sub_nonneg.mpr hz.2.le)) _) (pg z)
  have e (y : ℝ) : heatKernel A (x-y) * Limit.shot σ g t y = ∫ z, H z y ∂σ := by
    rw [past_shot,Measure.restrict_eq_self_of_ae_mem past]
    exact (integral_const_mul _ _).symm
  simp_rw [e]
  refine ⟨ii.integral_prod_right,?_⟩
  rw [integral_integral_swap (f:=fun y z => H z y) ii.swap]
  exact integral_congr_ae (past.mono inner)


variable {n : ℕ} {E : Set ℝ} {T : ℝ≥0}
noncomputable def zone (n : ℕ) (T : ℝ≥0) (E : Set ℝ) : Set Point :=
  {z | z.2.1 ∈ E} ∩ sector n T

theorem zoneMeas (n : ℕ) (T : ℝ≥0) (me : MeasurableSet E) : MeasurableSet (zone n T E) :=
  (show MeasurableSet {z : Point | z.2.1 ∈ E} from measurable_snd.fst me).inter (sector_meas n T)

theorem zoneFinite (h : Boxes n σ) (T : ℝ≥0) (E : Set ℝ) : IsFiniteMeasure (σ.restrict (zone n T E)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono fun z hz => show z ∈ region n T from
    ⟨⟨hz.2.1,hz.2.2.1.le⟩,hz.2.2.2⟩) (lt_top_iff_ne_top.mpr (h.2.1 T))

theorem markBounds (p : Scheme) (u : Profile) (z : Point) :
    0 ≤ strength p u z ∧ (z.2.2 ≤ (n:ℝ) → strength p u z ≤ p.n^p.γ * n) := by
  have v := (SHEClosed.Joint.evolution p).bounds z.2.1 (u z.1 z.2.1)
  exact ⟨mul_nonneg v.1 (le_max_right _ _),fun h =>
    mul_le_mul v.2 (max_le h (by positivity)) (le_max_right _ _) (v.1.trans v.2)⟩

theorem markMeas (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) :
    Measurable (strength p (field p μ d M)) := by
  have mf := (field_meas p μ d).comp
    (f:=fun z : Point => (M,(z.1:ℝ),z.2.1)) (by fun_prop)
  exact ((measurable_cutoff p.support p.n p.ξ p.γ).comp
    (measurable_snd.fst.prodMk mf)).mul (measurable_snd.snd.max measurable_const)

noncomputable def ray (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) (T : ℝ≥0)
    (A x : ℝ) (z : Point) :=
  heatKernel (A+((T:ℝ)-z.1)) (x-z.2.1) * strength p (field p μ d M) z

theorem markFinite (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape)
    (h : Boxes n σ) (T : ℝ≥0) (E : Set ℝ) :
    Integrable (strength p (field p μ d M)) (σ.restrict (zone n T E)) := by
  have := zoneFinite h T E
  refine (integrable_const (p.n^p.γ * n)).mono' (markMeas p μ d M).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae h.2.2] with z hz
  rw [Real.norm_of_nonneg (markBounds (n:=n) p _ z).1]
  exact (markBounds p _ z).2 hz

theorem rayMeas (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape) (T : ℝ≥0) (A x : ℝ) :
    Measurable (ray p μ d M T A x) := by
  have mk : Measurable (fun z : Point => heatKernel (A+((T:ℝ)-z.1)) (x-z.2.1)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  exact mk.mul (markMeas p μ d M)

theorem rayNonneg (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape)
    (T : ℝ≥0) (A x : ℝ) (z : Point) : 0 ≤ ray p μ d M T A x z :=
  mul_nonneg (heatKernel_nonneg _ _) (markBounds (n:=0) p _ z).1

theorem rayFinite (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape)
    (h : Boxes n σ) (T : ℝ≥0) (me : MeasurableSet E) (ha : 0 < A) (x : ℝ) :
    IntegrableOn (ray p μ d M T A x) (zone n T E) σ := by
  refine ((markFinite p μ d M h T E).const_mul (heatKernel A 0)).mono'
    (rayMeas p μ d M T A x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (zoneMeas n T me)] with z hz
  rw [Real.norm_of_nonneg (rayNonneg p μ d M T A x z)]
  exact mul_le_mul_of_nonneg_right (futurePeak ha (le_add_of_nonneg_right
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hz.2.2.1.le))) _) (markBounds (n:=n) p _ z).1

theorem rayProjection (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ) (M : Tape)
    (h : Boxes n σ) (T : ℝ≥0) (me : MeasurableSet E) (ha : 0 < A) (x : ℝ) :
    let f := fun y => heatKernel A (x-y) * Limit.shot (σ.restrict (zone n T E))
      (strength p (field p μ d M)) T y
    Integrable f ∧ (∫ y, f y) = ∫ z in zone n T E, ray p μ d M T A x z ∂σ := by
  have := zoneFinite h T E
  refine shotProjection ?_ (markMeas p μ d M) (fun z => (markBounds (n:=n) p _ z).1)
    (markFinite p μ d M h T E) ha x
  filter_upwards [ae_restrict_mem (zoneMeas n T me)] with z hz
  exact ⟨hz.2.1,NNReal.coe_lt_coe.mpr hz.2.2.1⟩
end CriticalGeometry

import Actual.StripAbsorb

/-!
Marked second norm, v8. Adapt the argument of Unified.Local17.HeatProj.mild_uniform
to the unified SHEClosed constants and the tested H-equation itself. The integer
strip has no second-moment or mean input. Only pathwise membership in E is used as a field regularity assumption.
-/
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEUnified.K2

open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild SheTheorem Stable
open scoped SHEClosed.Actual.Tight
variable {T : ℕ} {a γ : ℝ} {δ : Index} {C : ℝ≥0∞}

open Driven PathSpace
open scoped RealInnerProductSpace BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k : ℕ}

/-- The observed, compensated finite sum for the original approximate field,
paired with any deterministic vector of the strip. -/
def FiniteOn (P : Measure Ω) (N : Ω → Measure Point) (ν : Measure Point)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (γ : ℝ) (v : Paths.Field Ω)
    (T : ℕ) : Prop :=
  ∀ w : H T, (fun ω => ⟪w,X T v ω - deterministic T μ hk⟫) =ᵐ[P]
    finiteNoise N ν (marked b γ k v) (test w)

section Level
variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)

/-- The finite-scheme Hilbert equation paired with every deterministic vector.
The time cutoff is in test w, hence evaluation at T+1 adds no extra marks. -/
def MildOn (γ : ℝ) (v : Paths.Field Ω) (T : ℕ) : Prop :=
  ∀ w : H T, (fun ω => ⟪w,X T v ω - deterministic T μ hk⟫) =ᵐ[P]
    D.value (noiseCoord L b γ v w) (T+1:ℕ)

theorem mild_of_finite (hp : Paths.PredictableField F.predictable v)
    (hs : FiniteOn P (Driven.observed D L) (Limit.select L (intensity δ)) μ b hk γ v T) :
    MildOn D L μ b hk γ v T := by
  intro w
  exact (hs w).trans (EventuallyEq.of_eq (pre_eq D L b γ (test_good w) (test_within w) hp))

-- A second entry from the a.e. shot equation (Local17.HeatProj.mild_center).
theorem shot_meas {ν : Measure Point} [SFinite ν] {g : Point → ℝ} (hg : Measurable g) :
    Measurable (fun z : Plane => shot ν g z.1 z.2) := by
  have hi : Measurable (fun u : Plane × Point =>
      heatKernel (u.1.1-u.2.1) (u.1.2-u.2.2.1) *
        (Ioi (0:ℝ≥0)).indicator (fun _ => g u.2) u.2.1) := by
    have hh : Measurable (fun u : Plane × Point =>
        heatKernel (u.1.1-u.2.1) (u.1.2-u.2.2.1)) := by
      unfold heatKernel
      refine Measurable.ite (measurableSet_lt measurable_const
        (show Measurable (fun u : Plane × Point => u.1.1 - (u.2.1:ℝ)) by fun_prop))
        ?_ measurable_const
      fun_prop
    refine hh.mul ?_
    simp only [indicator,mem_Ioi]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
      (hg.comp measurable_snd) measurable_const
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

include h in
theorem mild_of_stage (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : StageMild P μ k (Driven.observed D L) (Limit.select L (intensity δ)) b γ v) :
    MildOn D L μ b hk γ v T := by
  intro w
  have hy := X_ae T hp (path_rep hv)
  obtain ⟨hν',hi⟩ := finite_on_boxes b h.range.1 h.range.2 hp (Limit.boxes D L).1 (Limit.boxes D L).2 1
  filter_upwards [hi,hs,hy] with ω hw he' he
  obtain ⟨hN',hi'⟩ := hw
  have hm : Measurable (marked b γ k v ω) :=
    mark_meas _ _ _ _ ((predictable_measurable F hp).comp
      (show Measurable (fun z : ℝ≥0 × ℝ => ((z.1,ω),z.2)) by fun_prop))
  apply Eq.trans _ (congrFun (pre_eq D L b γ (test_good w) (test_within w) hp) ω)
  refine pair_of_shots hm (hi' T).1 (hi' T).2 w (X T v ω) (deterministic T μ hk) ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
    (((Lp.stronglyMeasurable _).measurable.add (shot_meas hm)).sub (shot_meas hm)))).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod (deterministic_ae T μ hk),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self he'] with t ht hd hs'
  filter_upwards [ht,hd,hs'] with x hx hx' heq
  simp only [Pi.sub_apply,Pi.add_apply,hx,hx']
  exact heq

include h in
theorem mild_expected (hp : Paths.PredictableField F.predictable v)
    (hs : MildOn D L μ b hk γ v T) (w : H T) :
    Integrable (fun ω => ⟪w,X T v ω⟫) P ∧
    (∫ ω, ⟪w,X T v ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫ := by
  have hw := active_window L b h (test_good w) (test_within w) hp
  obtain ⟨hi,he⟩ := simple_mean D hw (T+1:ℕ)
  have heq := hs w
  simp only [inner_sub_right, noiseCoord] at heq
  have hint := hi.congr heq.symm
  have hi' := hint.add (integrable_const ⟪w,deterministic T μ hk⟫)
  simp only [Pi.add_def,sub_add_cancel] at hi'
  rw [← integral_congr_ae heq,integral_sub hi' (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_eq_zero] at he
  exact ⟨hi',he⟩

variable [F.IsComplete P] [F.IsRightContinuous]

include h in
theorem mild_moment (A : H T →L[ℝ] H T) (hc : C ≠ ∞) (hl : ScaleBound δ (weight L) a C)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : MildOn D L μ b hk γ v T) :
    (∫⁻ ω, ‖A (X T v ω - deterministic T μ hk)‖ₑ ∂P) ≤
      momentK a C * ∫⁻ ω, costInt A b γ k v ω ^ (1/a) ∂P := by
  have hm := X_meas T hp (path_rep hv)
  have hcst : Measurable (costInt A b γ k v) :=
    ((amp_meas A b γ k hp).eNorm.pow_const a).lintegral_prod_right'
  have hX : Measurable (fun ω => ‖A (X T v ω - deterministic T μ hk)‖ₑ) :=
    (A.continuous.measurable.comp (hm.sub measurable_const)).eNorm
  simpa only [ENNReal.rpow_one,momentK] using clock_tail_moment P hX hcst zero_lt_one h.lower
    (tailK_fin hc) (fun _ hu => projected_tail D L b h A hc hl hp
      (Y:=fun ω => X T v ω - deterministic T μ hk) (hs ·) hu)

include h in
theorem mild_norm (hc : C ≠ ∞) (hl : ScaleBound δ (weight L) a C)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : MildOn D L μ b hk γ v T) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V v) ω ∂P) ≤ Tight.radius T * μ.toMeasure univ +
      momentK a C * Tight.radius T * (∫⁻ ω, normP (Clock.spaceTime T) a (coef b γ k v) ω ∂P) := by
  rw [← lintegral_congr_ae (normP_eq T hp (path_rep hv))]
  let d := deterministic T μ hk
  let R := Tight.radius T * μ.toMeasure univ
  have h1 (ω : Ω) : ‖X T v ω‖ₑ ≤ R + ‖X T v ω - d‖ₑ :=
    (by simpa only [add_sub_cancel] using eNorm_add_le d (X T v ω - d) :
      ‖X T v ω‖ₑ ≤ ‖d‖ₑ + ‖X T v ω - d‖ₑ).trans (add_le_add_left (deterministic_bound T μ hk) _)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,mul_assoc]
  refine add_le_add le_rfl ((mild_moment D L μ b hk h (ContinuousLinearMap.id ℝ (H T)) hc hl hp hv hs).trans
    (mul_le_mul_right ?_ _))
  rw [← lintegral_const_mul' _ _ (radius_fin T)]
  exact lintegral_mono (cost_id T b h k v)

include h in
theorem mild_uniform (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞) (hl : ScaleBound δ (weight L) a C)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : MildOn D L μ b hk γ v T) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V v) ω ∂P) ≤ bound T μ a γ C := by
  have heat := expected_mean μ hk T hp (path_rep hv) (mild_expected D L μ b hk h hp hs)
  have hmass : (∫⁻ ω, mass (Clock.spaceTime T) (V v) ω ∂P) = startMass T μ := by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact heat_mass μ (by exact_mod_cast hT) hn
  have h₁ := mild_norm D L μ b hk h hc hl hp hv hs
  have hd := ENNReal.mul_ne_top (radius_fin T) (measure_ne_top μ.toMeasure univ)
  have hr := ENNReal.mul_ne_top (momentK_fin a hc) (radius_fin T)
  have hf := h₁.trans_lt (ENNReal.add_lt_top.mpr ⟨hd.lt_top,
    (ENNReal.mul_ne_top hr (finite_coef (P:=P) b h T v)).lt_top⟩)
  obtain ⟨hl,hh,_,hh'⟩ := exponents h
  have he := ENNReal.mul_ne_top hr (ENNReal.rpow_ne_top_of_nonneg hl.le (startMass_fin T μ))
  have hi := expectation_interp (P:=P) (Clock.spaceTime T) univ b h k hp
  rw [Measure.restrict_univ,hmass] at hi
  have ht := h₁.trans (add_le_add le_rfl (mul_le_mul_right hi _))
  rw [← mul_assoc (momentK a C * Tight.radius T)] at ht
  rcases hh.eq_or_lt with hh|hh
  · rw [← hh,ENNReal.rpow_zero,mul_one] at ht
    have h₀ := ENNReal.ofReal_le_ofReal (show (Tight.radius T * μ.toMeasure univ).toReal +
        (momentK a C * Tight.radius T * startMass T μ ^ expL a γ).toReal ≤
        Weighted.absorbC 0 (Tight.radius T * μ.toMeasure univ).toReal
          (momentK a C * Tight.radius T * startMass T μ ^ expL a γ).toReal by
      simp only [Weighted.absorbC,sub_zero,div_one,Real.rpow_one]
      linarith [ENNReal.toReal_nonneg (a:=Tight.radius T * μ.toMeasure univ),
        ENNReal.toReal_nonneg (a:=momentK a C * Tight.radius T * startMass T μ ^ expL a γ)])
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hd,ENNReal.ofReal_toReal he] at h₀
    unfold bound
    rw [← hh]
    exact (ht.trans h₀).trans (le_mul_of_one_le_right zero_le (le_add_self))
  · apply Weighted.absorb_en hf.ne hd he ENNReal.one_ne_top hh hh'
    rwa [mul_one]

end Level

omit m in
/-- Compare the two actual strip measures. No extension of a moment assumption. -/
theorem norm_restrict {t : ℝ} (ht : t ≤ (T:ℝ)) (f : Conditional.Field Ω) (ω : Ω) :
    normP (box t) 2 f ω ≤ normP (Clock.spaceTime T) 2 f ω := by
  have hsub : box t ≤ Clock.spaceTime T := by
    rw [strip_box]
    unfold box
    exact Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl) le_rfl
  unfold normP
  exact ENNReal.rpow_le_rpow (lintegral_mono' hsub le_rfl) (by norm_num)

/-- The endpoint is stated without the zero power, including for a zero field. -/
theorem endpoint [IsProbabilityMeasure P] (t : ℝ) (S : Set Plane)
    (b : Scheme a) (h : Admissible a γ) (hj : a * γ = 1) (k : ℕ)
    (hp : Paths.PredictableField F.predictable v) :
    (∫⁻ ω, normP ((box t).restrict S) a (coef b γ k v) ω ∂P) ≤
      (∫⁻ ω, mass ((box t).restrict S) (V v) ω ∂P) ^ (1/a) := by
  let : SFinite (box t) := by unfold box; infer_instance
  simpa [expL,expH,hj,show (2:ℝ)-1 = 1 by norm_num] using
    expectation_interp (P:=P) (box t) S b h k hp

theorem zero_strip (P : Measure Ω) (S : Set Plane) (f g : Conditional.Field Ω)
    (ha : 0 < a) :
    (∫⁻ ω, normP (box 0) 2 f ω ∂P) = 0 ∧
    (∫⁻ ω, normP ((box 0).restrict S) a g ω ∂P) = 0 ∧
    (∫⁻ ω, mass ((box 0).restrict S) f ω ∂P) = 0 := by
  simp [box,normP,mass,ha]

section Family

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
  [∀ n, (Fn n).IsRightContinuous]
  (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
  (L : ∀ n, 2 ≤ n → Layer δ n)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
  (u : ∀ n, Paths.Field (Ωn n))

include h in
/-- The two v8 conclusions. The probability space may change with the index.
The coefficient is evaluated on the given field, without a canonical-stage assumption. -/
theorem marked_second_norm {t : ℝ} (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) N) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-a*γ)/a) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(a*γ-1)/a) := by
  constructor
  · obtain ⟨N,hN⟩ := exists_nat_gt t
    have hpos : 0 < N := by exact_mod_cast ht.trans_lt hN
    refine lt_of_le_of_lt ?_ (bound_fin N μ a γ C).lt_top
    refine iSup_le fun n => iSup_le fun hn => ?_
    exact (lintegral_mono (norm_restrict hN.le (V (u n)))).trans
      (mild_uniform (D n hn) (L n hn) μ b (by omega) h hpos hn hc
        (hl n hn) (hp n hn) (hv n hn) (hs n hn N hpos))
  · intro n hn S _
    let : SFinite (box t) := by unfold box; infer_instance
    exact expectation_interp (P:=Pn n) (box t) S b h n (hp n hn)

theorem marked_truncated (b : Scheme δ.val) (h : Admissible δ.val γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      FiniteOn (Pn n) (Driven.observed (D n hn) (truncated δ (by omega : 0 < n)))
        ((intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(n:ℝ)) (n:ℝ)))
        μ b (by omega : 0 < n) γ (u n) N) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) δ.val (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-δ.val*γ)/δ.val) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(δ.val*γ-1)/δ.val) := by
  refine marked_second_norm D (fun n hn => truncated δ (by omega : 0 < n))
    μ b h u ht (BridgeScale.C_lt_top δ).ne (fun n hn => truncated_scale δ (by omega : 0 < n)) hp hv ?_
  intro n hn N hN
  apply mild_of_finite _ _ _ _ _ (hp n hn)
  rw [truncated_intensity]
  exact hs n hn N hN

theorem marked_atomic (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      FiniteOn (Pn n) (Driven.observed (D n hn) (atomic δ (by omega : 0 < n)))
        (((volume : Measure ℝ).comap NNReal.toReal).prod
          (volume.prod (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ)))))
        μ b (by omega : 0 < n) γ (u n) N) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) 2 (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-2*γ)/2) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(2*γ-1)/2) := by
  refine marked_second_norm D (fun n hn => atomic δ (by omega : 0 < n))
    μ b h u ht (C:=2) (by norm_num) (fun n hn => atomic_scale δ (by omega : 0 < n)) hp hv ?_
  intro n hn N hN
  apply mild_of_finite _ _ _ _ _ (hp n hn)
  rw [atomic_intensity]
  exact hs n hn N hN

end Family

/-- Plug directly into the conditional marked-clock interface on a common sample space. -/
theorem marked_second_norm_conditional {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {F : ℕ → Filtration ℝ≥0 m} [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
    (D : ∀ n, 2 ≤ n → MarkedPRM δ (P n) (F n)) (L : ∀ n, 2 ≤ n → Layer δ n)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ) (u : ℕ → Paths.Field Ω)
    {t : ℝ} (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (F n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂P n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) N) :
    MarkedSecondNorm P μ t a γ (values (fromPaths u)) (Conditional.marks b γ (fromPaths u)) := by
  intro _ _
  have he : values (fromPaths u) = fun n => V (u n) := by
    funext n ω z
    simp [values,fromPaths,V,value,slices]
  rw [he]
  exact marked_second_norm (Ωn:=fun _ => Ω) (mn:=fun _ => m) (Pn:=P) (Fn:=F)
    D L μ b h u ht hc hl hp hv hs

/-! Native atomic drivers. No realization as a thinning is needed here.
For an elementary sum, the new compensated increment is independent of the
previous sum and its predictable multiplier. Its variance is twice the area
since each mark has size 1/k and intensity 2k². -/
section Native
variable [IsProbabilityMeasure P]

inductive Cells (P : Measure Ω) (T : ℕ) : Lp (H T) 2 P → ℝ → Prop where
  | zero : Cells P T 0 0
  | add {U B Z : Lp (H T) 2 P} {e area : ℝ} {ξ : Ω → ℝ}
      (prev : Cells P T U e)
      (inc : ∀ᵐ ω ∂P, Z ω = ξ ω • B ω)
      (ind : IndepFun (fun ω => (U ω,B ω)) ξ P)
      (meas : Measurable ξ)
      (center : (∫ ω, ξ ω ∂P) = 0)
      (var : (∫ ω, ξ ω ^ 2 ∂P) = 2 * area) :
      Cells P T (U + Z) (e + area * ‖B‖^2)

theorem cells_moments {U : Lp (H T) 2 P} {e : ℝ} (hs : Cells P T U e) :
    (∀ w : H T, ⟪Lp.const 2 P w,U⟫ = 0) ∧ ‖U‖^2 = 2*e := by
  induction hs with
  | zero => simp
  | @add U B Z e area ξ _ inc ind meas center var ih =>
    have ortho (W : Lp (H T) 2 P) (hind : IndepFun (fun ω => ⟪W ω,B ω⟫) ξ P) :
        ⟪W,Z⟫ = 0 := by
      rw [L2.inner_def]
      refine Eq.trans (integral_congr_ae (g:=(fun ω => ⟪W ω,B ω⟫) * ξ) ?_) ?_
      · filter_upwards [inc] with ω hw
        simp only [Pi.mul_apply,hw,real_inner_smul_right,mul_comm]
      · rw [hind.integral_mul_eq_mul_integral
          (L2.integrable_inner (𝕜:=ℝ) W B).aestronglyMeasurable meas.aestronglyMeasurable,
          center,mul_zero]
    constructor
    · intro w
      rw [inner_add_right,ih.1 w,zero_add]
      apply ortho
      have hi := ind.comp (show Measurable (fun p : H T × H T => ⟪w,p.2⟫) by fun_prop)
        measurable_id
      refine hi.congr ?_ (EventuallyEq.rfl)
      filter_upwards [Lp.coeFn_const 2 P w] with ω hw
      simp
    · have hu := ortho U (ind.comp
        (show Measurable (fun p : H T × H T => ⟪p.1,p.2⟫) by fun_prop) measurable_id)
      have hz : ‖Z‖^2 = ‖B‖^2 * (2*area) := by
        have hi : IndepFun (fun ω => ⟪B ω,B ω⟫) (fun ω => ξ ω ^ 2) P :=
          ind.comp (show Measurable (fun p : H T × H T => ⟪p.2,p.2⟫) by fun_prop)
            (show Measurable (fun x : ℝ => x ^ 2) by fun_prop)
        rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,
          ← var,← hi.integral_mul_eq_mul_integral (L2.integrable_inner (𝕜:=ℝ) B B).aestronglyMeasurable
            (meas.pow_const 2).aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [inc] with ω hw
        simp only [Pi.mul_apply,hw,real_inner_smul_left,real_inner_smul_right]
        ring
      rw [norm_add_sq_real,hu,hz,ih.2]
      ring

/-- An actual cell of area A carries a Poisson count of mean 2 k² A.
Differences on common refinements use these same independent increments. -/
inductive CountSum (P : Measure Ω) (T k : ℕ) : Lp (H T) 2 P → ℝ → Prop where
  | zero : CountSum P T k 0 0
  | add {U B Z : Lp (H T) 2 P} {e : ℝ} {r : ℝ≥0} {N : Ω → ℕ}
      (prev : CountSum P T k U e)
      (inc : ∀ᵐ ω ∂P, Z ω = (((N ω:ℝ) - r) / k) • B ω)
      (ind : IndepFun (fun ω => (U ω,B ω)) N P)
      (meas : Measurable N) (law : P.map N = poissonMeasure r) :
      CountSum P T k (U + Z) (e + ((r:ℝ) / (2 * (k:ℝ)^2)) * ‖B‖^2)

theorem of_countSum {U : Lp (H T) 2 P} {e : ℝ} (hk : 0 < k)
    (hs : CountSum P T k U e) : Cells P T U e := by
  induction hs with
  | zero => exact .zero
  | @add U B Z e r N _ inc ind meas law ih =>
    have hm := poisson_moments r
    rw [← law, integral_map meas.aemeasurable (f:=fun n => (n:ℝ))
      Measurable.of_discrete.aestronglyMeasurable,
      integral_map meas.aemeasurable (f:=fun n => (n:ℝ)^2)
        Measurable.of_discrete.aestronglyMeasurable] at hm
    have h : MemLp (fun ω => (N ω:ℝ)) 2 P := hm.1.comp_of_map meas.aemeasurable
    have he := hm.2.1
    have hsq := hm.2.2
    have hi := h.integrable one_le_two
    let g := fun n : ℕ => ((n:ℝ) - r)/k
    have hg : Measurable g := .of_discrete
    refine Cells.add (ξ:=g ∘ N) ih inc (ind.comp measurable_id hg) (hg.comp meas) ?_ ?_
    · simp only [Function.comp_apply,g,integral_div,integral_sub hi (integrable_const _),he]
      simp
    · have h₂ := hi.const_mul (2*(r:ℝ))
      have hvar : (∫ ω, ((N ω:ℝ) - r)^2 ∂P) = r := by
        simp_rw [sub_sq]
        have ha := integral_add (h.integrable_sq.sub h₂) (integrable_const ((r:ℝ)^2))
        simp only [Pi.sub_apply] at ha
        simp_rw [show ∀ x : ℝ, 2*x*r = 2*(r:ℝ)*x by intro x; ring]
        rw [ha,integral_sub h.integrable_sq h₂,integral_const_mul,he,hsq,integral_const]
        simp
        ring
      simp only [Function.comp_apply,g,div_pow,integral_div,hvar]
      field_simp

/-- Simple approximation of the original compensated integral. On a common
refinement the difference is another elementary sum. Cauchy control concerns
only the energies of the *input* differences. No moment of the limit is given. -/
def AtomicOn (P : Measure Ω) (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k)
    (γ : ℝ) (v : Paths.Field Ω) (T : ℕ) : Prop :=
  ∃ (Z : ℕ → Lp (H T) 2 P) (e : ℕ → ℝ),
    (∀ j, CountSum P T k (Z j) (e j)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ j, ∀ m ≥ j, ∀ n ≥ j,
      ∃ d : ℝ, CountSum P T k (Z m - Z n) d ∧ d < ε) ∧
    Tendsto (fun j => ENNReal.ofReal (e j)) atTop
      (𝓝 (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P)) ∧
    TendstoInMeasure P (fun j ω => Z j ω) atTop (fun ω => X T v ω - deterministic T μ hk)

variable (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k) (h : Admissible 2 γ)

theorem atomic_limit (hs : AtomicOn P μ b hk γ v T) :
    ∃ U : Lp (H T) 2 P, (∀ᵐ ω ∂P, U ω = X T v ω) ∧
      (∀ w : H T, Integrable (fun ω => ⟪w,X T v ω⟫) P ∧
        (∫ ω, ⟪w,X T v ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫) ∧
      ‖U‖ₑ^2 = ‖deterministic T μ hk‖ₑ^2 +
        2 * (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) := by
  obtain ⟨Z,e,hZ,hd,he,hy⟩ := hs
  have hc : CauchySeq Z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := hd (ε^2/2) (by positivity)
    refine ⟨j,fun m hm n hn => ?_⟩
    obtain ⟨d,hcell,hsmall⟩ := hj m hm n hn
    rw [dist_eq_norm]
    nlinarith [(cells_moments (of_countSum hk hcell)).2]
  obtain ⟨M,hm⟩ := cauchySeq_tendsto_of_complete hc
  have ha := tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hm) hy
  have hz (w : H T) : ⟪Lp.const 2 P w,M⟫ = 0 := by
    have hh := (tendsto_const_nhds (x:=Lp.const 2 P w)).inner (𝕜:=ℝ) hm
    exact tendsto_nhds_unique hh ((tendsto_const_nhds (x:=(0:ℝ))).congr
      (fun j => ((cells_moments (of_countSum hk (hZ j))).1 w).symm))
  let d := deterministic T μ hk
  let U := Lp.const 2 P d + M
  have hu : ∀ᵐ ω ∂P, U ω = X T v ω := by
    filter_upwards [Lp.coeFn_add (Lp.const 2 P d) M,Lp.coeFn_const 2 P d,ha] with ω hw hw' hw''
    rw [show U = _ from rfl,hw,Pi.add_apply,hw',hw'']
    exact add_sub_cancel _ _
  refine ⟨U,hu,?_,?_⟩
  · intro w
    have hi : (fun ω => ⟪(Lp.const 2 P w) ω,U ω⟫) =ᵐ[P] (fun ω => ⟪w,X T v ω⟫) := by
      filter_upwards [hu,Lp.coeFn_const 2 P w] with ω hw hw'
      rw [hw,hw']; rfl
    refine ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr hi,?_⟩
    rw [← integral_congr_ae hi,← L2.inner_def,show U = Lp.const 2 P d + M from rfl,
      inner_add_right,hz,add_zero,L2.inner_def]
    refine Eq.trans ?_ (show (∫ _ : Ω, ⟪w,d⟫ ∂P) = ⟪w,d⟫ by simp)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 P w,Lp.coeFn_const 2 P d] with ω hw hw'
    rw [hw,hw']; rfl
  · have hlim := ENNReal.tendsto_ofReal (hm.norm.pow 2)
    have hsq : ‖M‖ₑ^2 = 2 * (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
      apply tendsto_nhds_unique hlim
      rw [two_mul]
      refine (he.add he).congr (fun j => ?_)
      rw [← two_mul]
      rw [(cells_moments (of_countSum hk (hZ j))).2,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [← hsq,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),show U = Lp.const 2 P d + M from rfl,
      norm_add_sq_real,hz,mul_zero,add_zero,Lp.norm_const _ _ _ (by norm_num),probReal_univ,
      Real.one_rpow,mul_one,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm]

omit m in
theorem sq_normP (ν : Measure Plane) (f : Conditional.Field Ω) (ω : Ω) :
    (normP ν 2 f ω)^2 = ∫⁻ z, f ω z ^ (2:ℝ) ∂ν := by
  rw [normP,← ENNReal.rpow_mul_natCast]
  norm_num

include h in
theorem cost_sq (hp : Paths.PredictableField F.predictable v) (ω : Ω) :
    costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ≤
      Tight.radius T ^ 2 * (mass (Clock.spaceTime T) (V v) ω ^ (2-2*γ) *
        ((normP (Clock.spaceTime T) 2 (V v) ω)^2) ^ (2*γ-1)) := by
  have hc := pow_le_pow_left (cost_id T b h k v ω) 2
  rw [← ENNReal.rpow_mul_natCast,show 1/(2:ℝ)*(↑(2:ℕ)) = 1 by norm_num,ENNReal.rpow_one,
    mul_pow,sq_normP] at hc
  refine hc.trans (mul_le_mul_right ?_ _)
  rw [sq_normP]
  have hl : 0 < 2-2*γ := by linarith [h.sub]
  have hh : 0 ≤ 2*γ-1 := by linarith [h.low]
  have hm : Measurable (V v ω) := (V_meas hp).comp (f:=fun z => (ω,z))
    (measurable_const.prodMk measurable_id)
  refine le_trans ?_ (product_powers (Clock.spaceTime T) hm (hm.pow_const (2:ℝ)) hl hh (by ring))
  apply lintegral_mono
  intro z
  dsimp only
  refine (ENNReal.rpow_le_rpow (coef_le b h k v ω z) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    ← ENNReal.rpow_add_of_nonneg _ _ hl.le (mul_nonneg (by norm_num) hh)]
  ring_nf

omit [IsProbabilityMeasure P] in
theorem sq_Lp (U : Lp (H T) 2 P) :
    ‖U‖ₑ^2 = ∫⁻ ω, ‖U ω‖ₑ^2 ∂P := by
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.stronglyMeasurable _).aestronglyMeasurable,ENNReal.toReal_ofNat,← ENNReal.rpow_mul_natCast]
  norm_num

def absorbBound (D E : ℝ≥0∞) (p : ℝ) : ℝ≥0∞ :=
  D + E + ENNReal.ofReal (Weighted.absorbC p D.toReal E.toReal) * (1+1:ℝ≥0∞)

theorem absorb_sq {A D E : ℝ≥0∞} {p : ℝ} (hA : A ≠ ∞) (hD : D ≠ ∞) (hE : E ≠ ∞)
    (hp : 0 ≤ p) (hp' : p < 1) (he : A ≤ D + E * A^p) :
    A ≤ absorbBound D E p := by
  rcases hp.eq_or_lt with h0|h0
  · rw [← h0,ENNReal.rpow_zero,mul_one] at he
    exact he.trans le_self_add
  · unfold absorbBound
    refine le_trans ?_ le_add_self
    apply Weighted.absorb_en hA hD hE ENNReal.one_ne_top h0 hp'
    rwa [mul_one]

def nativeBound (T : ℕ) (μ : FiniteMeasure ℝ) (γ : ℝ) :=
  1 + absorbBound ((Tight.radius T * μ.toMeasure univ)^2)
    (2 * (Tight.radius T ^ 2 * startMass T μ ^ (2-2*γ))) (2*γ-1)

include h in
theorem nativeBound_fin (T : ℕ) : nativeBound T μ γ ≠ ∞ := by
  have hL : 0 < 2-2*γ := by linarith [h.sub]
  have hr := radius_fin T
  have hm := measure_ne_top μ.toMeasure univ
  have hs := ENNReal.rpow_ne_top_of_nonneg hL.le (startMass_fin T μ)
  unfold nativeBound absorbBound
  finiteness

include h in
theorem native_uniform (hT : 0 < T) (hn : 2 ≤ k)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : AtomicOn P μ b hk γ v T) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V v) ω ∂P) ≤ nativeBound T μ γ := by
  obtain ⟨U,hu,hex,hiso⟩ := atomic_limit μ b hk hs
  have hu' : (fun ω => ‖U ω‖ₑ) =ᵐ[P] normP (Clock.spaceTime T) 2 (V v) := by
    filter_upwards [hu,normP_eq T hp (path_rep hv)] with ω hw hw'
    exact (congrArg (fun x : H T => ‖x‖ₑ) hw).trans hw'
  have heat := expected_mean μ hk T hp (path_rep hv) hex
  have hmass : (∫⁻ ω, mass (Clock.spaceTime T) (V v) ω ∂P) = startMass T μ := by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact heat_mass μ (by exact_mod_cast hT) hn
  have hl : 0 < 2-2*γ := by linarith [h.sub]
  have hh : 0 ≤ 2*γ-1 := by linarith [h.low]
  have hm : Measurable (mass (Clock.spaceTime T) (V v)) := (V_meas hp).lintegral_prod_right'
  have hsq : (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) ≤
      Tight.radius T ^ 2 * startMass T μ ^ (2-2*γ) * (‖U‖ₑ^2) ^ (2*γ-1) := by
    have hf : Tight.radius T ^ 2 ≠ ∞ := ENNReal.pow_ne_top (radius_fin T)
    have hi := product_powers P hm ((Lp.stronglyMeasurable U).measurable.eNorm.pow_const (2:ℕ))
      hl hh (by ring)
    rw [hmass,← sq_Lp] at hi
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hi _)
    rw [← lintegral_const_mul' _ _ hf]
    apply lintegral_mono_ae
    filter_upwards [hu'] with ω hw
    change ‖U ω‖ₑ = _ at hw
    rw [hw]
    exact cost_sq b h hp ω
  rw [← lintegral_congr_ae hu',← eLpNorm_one_eq_lintegral_eNorm
    (Lp.stronglyMeasurable U).aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [← Lp.eNorm_def]
  have hs' : ‖U‖ₑ ≤ 1 + ‖U‖ₑ^2 := by
    rcases le_total ‖U‖ₑ 1 with hu|hu
    · exact hu.trans le_self_add
    · exact (show ‖U‖ₑ ≤ ‖U‖ₑ^2 by rw [sq]; exact le_mul_of_one_le_right zero_le hu).trans le_add_self
  refine hs'.trans (add_le_add le_rfl (absorb_sq (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (radius_fin T) (measure_ne_top _ _)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (radius_fin T))
      (ENNReal.rpow_ne_top_of_nonneg hl.le (startMass_fin T μ)))) hh (by linarith [h.sub]) ?_))
  refine hiso.le.trans ?_
  exact add_le_add (pow_le_pow_left (deterministic_bound T μ hk) 2)
    ((mul_le_mul_right hsq 2).trans_eq (mul_assoc _ _ _).symm)

/-- Direct version for compensated independent cells without an auxiliary PRM. -/
theorem marked_native {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      AtomicOn (Pn n) μ b (by omega : 0 < n) γ (u n) N) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) 2 (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-2*γ)/2) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(2*γ-1)/2) := by
  constructor
  · obtain ⟨N,hN⟩ := exists_nat_gt t
    have hpos : 0 < N := by exact_mod_cast ht.trans_lt hN
    refine lt_of_le_of_lt ?_ (nativeBound_fin μ h N).lt_top
    refine iSup_le fun n => iSup_le fun hn => ?_
    exact (lintegral_mono (norm_restrict hN.le (V (u n)))).trans
      (native_uniform μ b (by omega : 0 < n) h hpos hn (hp n hn) (hv n hn) (hs n hn N hpos))
  · intro n hn S _
    let : SFinite (box t) := by unfold box; infer_instance
    exact expectation_interp (P:=Pn n) (box t) S b h n (hp n hn)

end Native

end SHEUnified.K2

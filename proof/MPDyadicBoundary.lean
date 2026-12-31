import MPDyadicMartingale

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology CompactlySupported
noncomputable section
namespace Unified.DotTakeover.MPDyadic
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ} {α γ k ρ T h : ℝ}

/-- The exact sequence, also in the notation used by downstream modules. -/
def seq (Φ : FM → ℝ) (X : Paths.Process Ω) (k ρ T : ℝ) (w : Ω) (n : ℕ) : Measure ℝ :=
  volume.withDensity (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)

omit m in
theorem seq_eq (Φ : FM → ℝ) (X : Paths.Process Ω) (k ρ T : ℝ) (w : Ω) (n : ℕ) :
    seq Φ X k ρ T w n = volume.withDensity (fun x => ENNReal.ofReal (D Φ X k ρ T n w x)) :=
  rfl

/-- From a zero start every dyadic term vanishes on a single event. -/
theorem zero_sequence (ini : ∀ᵐ w ∂P, X 0 w = 0) (mass : massInput P 0 X) (hz : Φ 0 = 0)
    (k ρ T : ℝ) : ∀ᵐ w ∂P, ∀ n, seq Φ X k ρ T w n = 0 := by
  refine ae_all_iff.mpr fun n => ?_
  let t := T - lag T n
  have hx : ∀ᵐ w ∂P, X t.toNNReal w = 0 := by
    by_cases ht : 0 < t
    · obtain ⟨hi,hu⟩ := mass t ht
      have hn : 0 ≤ (fun w => (X t.toNNReal w : Measure ℝ).real univ) :=
        fun _ => measureReal_nonneg
      have hm := (integral_eq_zero_iff_of_nonneg hn hi).mp
        (le_antisymm (by simpa using hu) (integral_nonneg hn))
      filter_upwards [hm] with w hw
      apply Subtype.ext
      change (X t.toNNReal w : Measure ℝ) = 0
      exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw)
    · rwa [Real.toNNReal_of_nonpos (le_of_not_gt ht)]
  filter_upwards [hx] with w hw
  have eq : (fun x => ENNReal.ofReal (D Φ X k ρ T n w x)) = 0 := by
    funext x
    have hn : zoomState 0 (lag T n) k x = 0 := Local17.Rescale.focusZero _ _ _
    change ENNReal.ofReal ((lag T n)^(-ρ) * Φ (zoomState (X t.toNNReal w) (lag T n) k x)) = 0
    rw [hw,hn,hz,mul_zero,ENNReal.ofReal_zero]
  rw [seq_eq,eq,withDensity_zero]

/-- Compatibility with the older half-scale indexing. -/
theorem lag_tail (T : ℝ) (n : ℕ) : lag T (n+1) = halfScale T n := by
  rw [lag,div_pow,one_pow,← div_eq_mul_one_div]
  rfl

theorem tail_version {B : Ω → Measure ℝ} (ht : 0 < T)
    (mb : Measurable[⨆ n, past F ht n] B) (fin : ∀ w, IsLocallyFiniteMeasure (B w))
    (h : ∀ᵐ w ∂P, realVague (seq Φ X k ρ T w) (B w) ∧ vagueOn (seq Φ X k ρ T w) (B w)) :
    boundaryLimit P F Φ X k ρ ht B := by
  have eq (n) : past F ht (n+1) = dyadicInfo F ht n := by
    change F (T-lag T (n+1)).toNNReal = F (T-halfScale T n).toNNReal
    rw [lag_tail]
  have le : (⨆ n, past F ht n) ≤ ⨆ n, dyadicInfo F ht n := by
    refine iSup_le fun n => le_iSup_of_le n ?_
    rw [← eq]
    exact (past F ht).mono (Nat.le_succ _)
  refine ⟨mb.mono le le_rfl,fin,?_⟩
  filter_upwards [h] with w hw
  have e (n) : volume.withDensity (boundarySequence Φ X k ρ T n w) =
      seq Φ X k ρ T w (n+1) := by
    change _ = volume.withDensity (boundaryDensity Φ X k ρ T (lag T (n+1)) w)
    rw [lag_tail]
    rfl
  simp_rw [e]
  exact ⟨fun g => (hw.1 g).comp (tendsto_add_atTop_nat 1),
    fun g mg a b cg => (hw.2 g mg a b cg).comp (tendsto_add_atTop_nat 1)⟩

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

/-- Actual restart and scaling. Both laws are built using the given driver. -/
theorem actual_inputs (sol : Theory15.BoundaryPower P F μ X u K α γ) :
    Paths.PathData P F α μ X u ∧ backwardHeat P F X ∧
      (∀ d, Shift.Transition P F X d (K d)) ∧
      zoomKernel K (Local17.Physical.powerIndex α γ) ∧ massInput P μ X := by
  rcases sol with ⟨W, h, rfl, rfl⟩ | ⟨δ, N, h, rfl, rfl⟩
  · have start := Local17.Zoom.start_of_weak h
    have a := Local17.Physical.white_actual_law.{v} h.admissible
    exact ⟨SHEClosed.Actual.Regularity.gaussian_paths h, gaussianBackwardHeat h,
      start.state_transition, Local17.Physical.actual_scaling a, (gaussianMassVariation h).1⟩
  · have start := Local17.Zoom.Jump.start_of_local h
    have a := Local17.Physical.jump_actual_law.{v} (a := δ) h.admissible
    exact ⟨SHEClosed.Actual.Regularity.stable_paths h, stableBackwardHeat h,
      start.state_transition, Local17.Physical.actual_scaling a, (stableMassVariation h).1⟩

/-- A version measurable in the dyadic past, with the very same version for
the legacy tail. For a zero start it may be chosen identically zero. -/
theorem full_version (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (e : EigenData K (Local17.Physical.powerIndex α γ) ρ Φ) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable[⨆ n, past F ht n] B ∧ Measurable B ∧
      (∀ w, IsLocallyFiniteMeasure (B w)) ∧ (μ = 0 → ∀ w, B w = 0) ∧
      boundaryLimit P F Φ X (Local17.Physical.powerIndex α γ) ρ ht B ∧
      ∀ᵐ w ∂P, realVague (seq Φ X (Local17.Physical.powerIndex α γ) ρ T w) (B w) ∧
        vagueOn (seq Φ X (Local17.Physical.powerIndex α γ) ρ T w) (B w) := by
  obtain ⟨path,mean,tr,z,mass⟩ := actual_inputs sol
  let k := Local17.Physical.powerIndex α γ
  have choose : ∃ B : Ω → Measure ℝ, Measurable[⨆ n, past F ht n] B ∧
      (∀ w, IsLocallyFiniteMeasure (B w)) ∧ (μ = 0 → ∀ w, B w = 0) ∧
      ∀ᵐ w ∂P, realVague (seq Φ X k ρ T w) (B w) ∧ vagueOn (seq Φ X k ρ T w) (B w) := by
    by_cases hμ : μ = 0
    · subst μ
      refine ⟨fun _ => 0,measurable_const,fun _ => inferInstance,fun _ _ => rfl,?_⟩
      filter_upwards [zero_sequence path.initial mass e.zero k ρ T] with w hw
      rw [show seq Φ X k ρ T w = fun _ => 0 from funext hw]
      exact ⟨fun _ => tendsto_const_nhds,fun _ _ _ _ _ => tendsto_const_nhds⟩
    obtain ⟨B,mb,fin,lim⟩ := measure_of_half path mean tr z e.meas e.dom e.half ht
    exact ⟨B,mb,fin,fun hz => (hμ hz).elim,lim⟩
  obtain ⟨B,mb,fin,zero,lim⟩ := choose
  exact ⟨B,mb,mb.mono (iSup_le fun n => (past F ht).le n) le_rfl,fin,zero,
    tail_version ht mb fin lim,lim⟩

/-- Original dyadic-boundary-measure-limit, starting at h₀ = T.
The universal quantifier over compact tests in `realVague` lies inside a.e. -/
theorem dyadic_boundary_measure_limit (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (e : EigenData K (Local17.Physical.powerIndex α γ) ρ Φ) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (Local17.Physical.powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) ∧
        vagueOn (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (Local17.Physical.powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  obtain ⟨B,_,mb,fin,_,_,lim⟩ := full_version sol e ht
  exact ⟨B,mb,fin,lim⟩

/-- Unbundled statement using precisely the spectral normalization and readQ.
This additionally supplies the form of the limit used in downstream tests. -/
theorem from_spectral (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (hr : 0 < ρ ∧ ρ < 1/2) (mf : Measurable Φ) (hz : Φ 0 = 0)
    (nn : ∀ ν, 0 ≤ Φ ν)
    (unit : Local17.HasWeightedNorm Local17.Physical.V (fun x => Φ x.val) 1)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ ν,
      Local17.readQ K Local17.Physical.focus (Local17.Physical.powerIndex α γ) b Φ ν =
        b^ρ * Φ ν) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧ (μ = 0 → ∀ w, B w = 0) ∧
      boundaryLimit P F Φ X (Local17.Physical.powerIndex α γ) ρ ht B ∧
      ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        realVague (fun n : ℕ => volume.withDensity
          (boundaryDensity Φ X (Local17.Physical.powerIndex α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w) := by
  obtain ⟨B,_,mb,fin,zero,tail,lim⟩ := full_version sol ⟨hr,mf,hz,nn,unit,eigen⟩ ht
  exact ⟨B,mb,zero,tail,lim.mono fun w hw => ⟨fin w,hw.1⟩⟩

theorem gaussian {W : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ X u)
    (e : EigenData (Shift.whiteKernel.{v} s.admissible)
      (Local17.Physical.powerIndex 2 γ) ρ Φ) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (seq Φ X (Local17.Physical.powerIndex 2 γ) ρ T w) (B w) ∧
        vagueOn (seq Φ X (Local17.Physical.powerIndex 2 γ) ρ T w) (B w) :=
  dyadic_boundary_measure_limit (F := F) (μ := μ) (u := u) (α := 2) (γ := γ)
    (.inl ⟨W,s,rfl,rfl⟩) e ht

theorem stable {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution N γ μ X u)
    (e : EigenData (Shift.jumpKernel.{v} (b := δ) s.admissible)
      (Local17.Physical.powerIndex δ.val γ) ρ Φ) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, Measurable B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (seq Φ X (Local17.Physical.powerIndex δ.val γ) ρ T w) (B w) ∧
        vagueOn (seq Φ X (Local17.Physical.powerIndex δ.val γ) ρ T w) (B w) :=
  dyadic_boundary_measure_limit (F := F) (μ := μ) (u := u) (α := δ.val) (γ := γ)
    (.inr ⟨δ,N,s,rfl,rfl⟩) e ht

theorem borel_martingale {G : Filtration ℕ m} {f : ℕ → Ω → ℝ → ℝ}
    (ad : ∀ n, Measurable[(G n).prod (inferInstance : MeasurableSpace ℝ)]
      fun p : Ω × ℝ => f n p.1 p.2)
    (nn : ∀ n w x, 0 ≤ f n w x) (i : ∀ n x, Integrable (fun w => f n w x) P)
    (step : ∀ n x, P[fun w => f (n+1) w x | G n] =ᵐ[P] fun w => f n w x)
    {C : ℝ} (b : ∀ x, (∫ w, f 0 w x ∂P) ≤ C)
    {g : ℝ → ℝ} (mg : Measurable g) (ig : Integrable g volume) :
    Martingale (fun n w => ∫ x, g x ∂fieldMeasure f n w) G P := by
  have a (n) := (ad n).mono (MeasurableSpace.prod_mono (G.le n) le_rfl) le_rfl
  have eq (n w) : (∫ x, g x ∂fieldMeasure f n w) = ∫ x, g x * f n w x := by
    have me : Measurable (fun x => f n w x) := (a n).comp (measurable_const.prodMk measurable_id)
    rw [fieldMeasure, integral_withDensity_eq_integral_toReal_smul me.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [ENNReal.toReal_ofReal (nn n w x),smul_eq_mul,mul_comm])
  have j (n) : Integrable (fun p : Ω × ℝ => g p.2 * f n p.1 p.2) (P.prod volume) := by
    have me : Measurable fun p : Ω × ℝ => g p.2 * f n p.1 p.2 :=
      (mg.comp measurable_snd).mul (a n)
    refine (integrable_prod_iff' me.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (i n x).const_mul (g x)), ?_⟩
    refine (ig.norm.mul_const C).mono'
      me.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul,Real.norm_of_nonneg (nn n _ _),integral_const_mul,sectionMean step]
    exact mul_le_mul_of_nonneg_left (b x) (norm_nonneg _)
  have ma {m' : MeasurableSpace Ω} {v : Ω → ℝ → ℝ}
      (mv : Measurable[m'.prod (inferInstance : MeasurableSpace ℝ)]
        fun p : Ω × ℝ => v p.1 p.2) :
      StronglyMeasurable[m'] (fun w => ∫ x, g x * v w x) := by
    let := m'
    exact ((mg.comp measurable_snd).mul mv).stronglyMeasurable.integral_prod_right'
  have adp (n) : StronglyMeasurable[G n] (fun w => ∫ x, g x * f n w x) :=
    ma (v := f n) (ad n)
  simp_rw [eq]
  refine martingale_nat adp (fun n => (j n).integral_prod_left) (fun n => ?_)
  refine ae_eq_condExp_of_forall_setIntegral_eq (G.le n) (j (n+1)).integral_prod_left
    (fun _ _ _ => (j n).integral_prod_left.integrableOn) ?_ (adp n).aestronglyMeasurable
  intro S hs _
  have swap (l) : (∫ w in S, ∫ x, g x * f l w x ∂volume ∂P) =
      ∫ x, g x * ∫ w in S, f l w x ∂P := by
    rw [integral_integral_swap (f := fun w x => g x * f l w x)
      ((j l).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    simp_rw [integral_const_mul]
  change (∫ w in S, ∫ x, g x * f n w x ∂volume ∂P) =
    ∫ w in S, ∫ x, g x * f (n+1) w x ∂volume ∂P
  rw [swap,swap]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← setIntegral_condExp (G.le n) (i (n+1) x) hs,
    integral_congr_ae (ae_restrict_of_ae (step n x))]

/-- Signed Borel L¹ tests include all bounded Borel compact tests. -/
theorem integrable_test_martingale (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (e : EigenData K (Local17.Physical.powerIndex α γ) ρ Φ) (ht : 0 < T)
    {g : ℝ → ℝ} (mg : Measurable g) (ig : Integrable g volume) :
    Martingale (fun n w => ∫ x, g x ∂seq Φ X (Local17.Physical.powerIndex α γ) ρ T w n)
      (past F ht) P := by
  obtain ⟨path,mean,tr,z,_⟩ := actual_inputs sol
  let k := Local17.Physical.powerIndex α γ
  have ad := D_meas path e.meas ht k ρ
  have nn := D_nonneg e.dom ht X k ρ
  have i := D_integrable path mean e.meas e.dom ht k ρ
  have step := D_step path mean tr z e.meas e.dom e.half ht
  obtain ⟨C,b⟩ := start_bound path.initial e.dom ht (i 0)
  exact borel_martingale (G := past F ht) (f := D Φ X k ρ T) ad nn i step b mg ig

theorem bounded_test_martingale (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (e : EigenData K (Local17.Physical.powerIndex α γ) ρ Φ) (ht : 0 < T)
    {g : ℝ → ℝ} (mg : Measurable g) {c : ℝ} (b : ∀ x, ‖g x‖ ≤ c)
    (cg : HasCompactSupport g) :
    Martingale (fun n w => ∫ x, g x ∂seq Φ X (Local17.Physical.powerIndex α γ) ρ T w n)
      (past F ht) P := by
  apply integrable_test_martingale sol e ht mg
  have j : Integrable ((tsupport g).indicator (fun _ => c)) volume :=
    (integrable_indicator_iff cg.measurableSet).mpr (integrableOn_const cg.measure_lt_top.ne)
  refine j.mono' mg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ tsupport g
  · rw [indicator_of_mem h]
    exact b x
  rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h,norm_zero]

end Unified.DotTakeover.MPDyadic

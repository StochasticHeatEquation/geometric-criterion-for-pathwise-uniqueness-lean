import Unified.DotTakeover.RegDensityEstimate

/- From the first moments of actual projected integrals to compact containment.
   Probability spaces and regularizations may vary freely with n. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open ClockRoot

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F : ∀ n, Filtration ℝ≥0 (m n)}
    [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}
    {d : ∀ n, ClockRoot.Driver (P n) (F n) a} {c : ℕ → Scheme a}
    {Z : ∀ n, Paths.Process (Ω n)} {u : ∀ n, Paths.Field (Ω n)}


section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] {Y : ∀ n, Ω n → W}

omit [∀ n, IsProbabilityMeasure (P n)] [CompleteSpace W] in
theorem tight_finite (hm : ∀ n, Measurable (Y n)) {R : ℝ≥0∞} (hr : R ≠ ∞)
    (hb : ∀ n, (∫⁻ ω, ‖Y n ω‖ₑ ∂P n) ≤ R) (U : Submodule ℝ W)
    [FiniteDimensional ℝ U] : TightRV P (fun n ω => U.starProjection (Y n ω)) := by
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  let y := fun n ω => U.orthogonalProjectionOnto (Y n ω)
  have hy : TightRV P y := by
    apply tight_of_moment hr
    · intro n
      exact ((U.orthogonalProjectionOnto.continuous.eNorm.measurable).comp (hm n)).aemeasurable
    intro n
    refine le_trans (lintegral_mono ?_) (hb n)
    intro ω
    dsimp only
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (U.norm_orthogonalProjectionOnto_apply_le _)
  exact hy.image (continuous_subtypeVal (p:=fun x => x ∈ U))

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem tight_from_errors (hm : ∀ n, Measurable (Y n)) {R : ℝ≥0∞} (hr : R ≠ ∞)
    (hb : ∀ n, (∫⁻ ω, ‖Y n ω‖ₑ ∂P n) ≤ R)
    (he : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (U : Submodule ℝ W) (_ : FiniteDimensional ℝ U), ∀ n,
        (∫⁻ ω, ‖Uᗮ.starProjection (Y n ω)‖ₑ ∂P n) ≤ ε) : TightRV P Y := by
  apply tight_approx
  intro r hδ ε hε
  have hd := ENNReal.ofReal_pos.mpr hδ
  obtain ⟨U,hu,hU⟩ := he _ (ENNReal.mul_pos hε.ne' hd.ne')
  refine ⟨_,tight_finite hm hr hb U,fun n => ?_⟩
  have hm' := (Uᗮ.starProjection.continuous.measurable.comp (hm n)).eNorm
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hm'.aemeasurable hd.ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hd.ne' ENNReal.ofReal_ne_top).mpr (hU n)))
  intro ω hw
  change ENNReal.ofReal r ≤ ‖Uᗮ.starProjection (Y n ω)‖ₑ
  rw [Submodule.starProjection_orthogonal_val,← ofReal_norm,← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hw)
end

/-- The mass step in Group11.Profiles.lift is valid also for these starts.
    Its fixed-time density conclusion would require the power coefficient. -/
theorem mass_bound (h : Tendsto ν atTop (𝓝 μ)) :
    ∃ B : ℝ≥0, ∀ n, (ν n).mass ≤ B := by
  obtain ⟨B,hB⟩ := ((FiniteMeasure.continuous_mass.tendsto _).comp h).bddAbove_range
  exact ⟨B,fun n => hB (mem_range_self n)⟩

variable {T : ℕ} {N : ∀ n, ℝ≥0 → Ω n → Conv.Space}

section Estimate
variable {L : ∀ n, Ω n → Conv.Space} {B : ℝ≥0}

/-- A simultaneous bound over all indices, keeping the operator arbitrary. -/
def Errors (P : ∀ n, Measure (Ω n)) (L : ∀ n, Ω n → Conv.Space)
    (ν : ℕ → FiniteMeasure ℝ) (T : ℕ) (a γ : ℝ) (B : ℝ≥0) : Prop :=
  ∀ (A : Operator) (r : ℝ) (ε z : ℝ≥0∞), ε ≠ ∞ → small T A r ε →
    allTail T ν r ≤ z → ∀ n, (∫⁻ ω, ‖A (L n ω)‖ₑ ∂P n) ≤ errorBound T a γ B z ε

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem errors_id (h : Tendsto ν atTop (𝓝 μ)) (e : Errors P L ν T a γ B) (n : ℕ) :
    (∫⁻ ω, ‖L n ω‖ₑ ∂P n) ≤ errorBound T a γ B 1 (heatRadius T) := by
  obtain ⟨s,hs⟩ := (ENNReal.tendsto_nhds_zero.mp (uniform_tail T h) 1 zero_lt_one).exists
  have hi : small T (ContinuousLinearMap.id ℝ Conv.Space) s (heatRadius T) := by
    constructor
    · intro x
      simp only [ContinuousLinearMap.id_apply,le_refl]
    intro t _ x _
    rw [ContinuousLinearMap.id_apply]
    exact atom_bound T t x
  have he := e (ContinuousLinearMap.id ℝ Conv.Space) s (heatRadius T) 1
    (ClockRoot.radius_fin T) hi hs n
  simp only [ContinuousLinearMap.id_apply] at he
  exact he

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem errors_proj (h : Tendsto ν atTop (𝓝 μ)) (ha : RootAux.Admissible a γ)
    (e : Errors P L ν T a γ B) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (U : Submodule ℝ Conv.Space) (_ : FiniteDimensional ℝ U), ∀ n,
      (∫⁻ ω, ‖Uᗮ.starProjection (L n ω)‖ₑ ∂P n) ≤ ε := by
  obtain ⟨r,hr,hle⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp (error_zero T ha B h) ε hε)).exists
  obtain ⟨U,hu,hU⟩ := finite_atoms T r (1/r) (by positivity)
  have he := e Uᗮ.starProjection r (ENNReal.ofReal (1/r)) (allTail T ν r)
    ENNReal.ofReal_ne_top hU le_rfl
  exact ⟨U,hu,fun n => (he n).trans hle⟩

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem tight_errors (h : Tendsto ν atTop (𝓝 μ)) (ha : RootAux.Admissible a γ)
    (hm : ∀ n, Measurable (L n)) (e : Errors P L ν T a γ B) : TightRV P L :=
  tight_from_errors (P:=P) (Y:=L) (W:=Conv.Space) hm
    (error_fin T ha B ENNReal.one_ne_top (ClockRoot.radius_fin T))
    (errors_id h e) (errors_proj h ha e)

theorem noise_errors (hB : ∀ n, (ν n).mass ≤ B)
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n))
    (j : ∀ n, (d n).Integral Conv.basis T (Conv.integrand T 1 (amplitude (c n) γ (u n))) (N n)) :
    Errors P (fun n => N n T) ν T a γ B := by
  intro A r ε z he hA hz n
  have ht : heatTail T (ν n) r ≤ z :=
    (le_iSup (fun i => heatTail T (ν i) r) n).trans hz
  exact noise_estimate (T:=T) (N:=N n) (d:=d n) (c:=c n) (A:=A)
    (hs n) (hB n) (j n) he hA ht

theorem noise_meas
    (j : ∀ n, (d n).Integral Conv.basis T (Conv.integrand T 1 (amplitude (c n) γ (u n))) (N n))
    (n : ℕ) : Measurable (N n T) := by
  have ha := ClockRoot.adapted (d:=d n) (b:=Conv.basis) (T:=(T:ℝ≥0)) (N:=N n)
    (H:=Conv.integrand T 1 (amplitude (c n) γ (u n))) (j n)
  exact (ha T).mono ((F n).le T) le_rfl

theorem tight_noise (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n))
    (j : ∀ n, (d n).Integral Conv.basis T (Conv.integrand T 1 (amplitude (c n) γ (u n))) (N n)) :
    TightRV P (fun n => N n T) := by
  obtain ⟨M,hM⟩ := mass_bound h
  have he := noise_errors (T:=T) (N:=N) hM hs j
  have hm := noise_meas (T:=T) (N:=N) (d:=d) (c:=c) (γ:=γ) (u:=u) j
  exact tight_errors (T:=T) (P:=P) (L:=fun n => N n T) h (input (hs 0)).2 hm he

end Estimate

end Group02.RegDensity

end

/- Restriction from the Hilbert integral on the plane, with a continuous map
   for the noise and strong convergence for the deterministic start. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open SHEUnified.Group24.WeakHeat (field field_ae strong)
open SHEClosed.Actual.PathSpace (path)

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F : ∀ n, Filtration ℝ≥0 (m n)}
    [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}
    {d : ∀ n, ClockRoot.Driver (P n) (F n) a} {c : ℕ → Scheme a}
    {Z : ∀ n, Paths.Process (Ω n)} {u : ∀ n, Paths.Field (Ω n)}


def restrictH (T : ℕ) (x : Conv.Space) : H T :=
  ((Lp.memLp x).mono_measure (le_plane T)).toLp _

theorem restrictH_ae (T : ℕ) (x : Conv.Space) :
    (restrictH T x : ℝ × ℝ → ℝ) =ᵐ[Clock.spaceTime T] (x : ℝ × ℝ → ℝ) :=
  MemLp.coeFn_toLp _

theorem continuous_restrictH (T : ℕ) : Continuous (restrictH T) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x:=𝓝 x)))
  intro y
  rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae ((restrictH_ae T y).sub (restrictH_ae T x))]
  exact ENNReal.toReal_mono ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (le_plane T))

def initial (T : ℕ) (μ : FiniteMeasure ℝ) : H T := restrictH T (Conv.init T μ)

theorem initial_ae (T : ℕ) (μ : FiniteMeasure ℝ) :
    (initial T μ : ℝ × ℝ → ℝ) =ᵐ[Clock.spaceTime T]
      fun z => HeatStart.evolve μ z.1 z.2 :=
  (restrictH_ae T _).trans (Conv.init_ae T μ)

theorem initial_limit {T : ℕ} (ht : 0 < T) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun i => initial T (ν i)) atTop (𝓝 (initial T μ)) := by
  have hT : 0 < (T:ℝ) := by exact_mod_cast ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (strong hT h)).congr' (.of_forall fun n => ?_)
  simp only [Lp.dist_def]
  rw [eLpNorm_congr_ae ((field_ae hT (ν n)).sub (field_ae hT μ)),
    eLpNorm_congr_ae ((initial_ae T (ν n)).sub (initial_ae T μ)),strip_box]
  rfl

theorem tight_initial {T : ℕ} (ht : 0 < T) (h : Tendsto ν atTop (𝓝 μ))
    (P : ∀ n, Measure (Ω n)) : TightRV P (fun n _ => initial T (ν n)) := by
  intro ε hε
  refine ⟨_,(initial_limit ht h).isCompact_insert_range,fun n => ?_⟩
  have he : {ω : Ω n | initial T (ν n) ∉ insert (initial T μ) (range (fun i => initial T (ν i)))} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hw => hw (mem_insert_of_mem _ (mem_range_self n))
  rw [he,measure_empty]
  exact zero_le

theorem tight_two {T : ℕ} (ht : 0 < T) (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n)) :
    TightRV P (fun n => X T (u n)) := by
  choose N j hr using fun n => (ClockRoot.original (input (hs n)).1 T).2.2
  have htight := (tight_initial ht h P).pair
    ((tight_noise (T:=T) (N:=N) h hs j).image (continuous_restrictH T))
  have hadd : Continuous (fun p : H T × H T => p.1 + p.2) := continuous_fst.add continuous_snd
  intro ε hε
  obtain ⟨K,hK,hb⟩ := htight.image hadd ε hε
  refine ⟨K,hK,fun n => le_trans (measure_mono_ae ?_) (hb n)⟩
  filter_upwards [X_ae T (pred (hs n)) (represented (hs n)),hr n] with ω hw hm
  have he : X T (u n) ω = initial T (ν n) + restrictH T (N n T ω) := by
    apply Lp.ext
    refine (hw.trans hm.2.2).trans ?_
    exact (((initial_ae T (ν n)).add (restrictH_ae T (N n T ω))).symm.trans
      (Lp.coeFn_add _ _).symm)
  intro h1 h2
  exact h1 ((congrArg (fun y => y ∈ K) he).mpr h2)

end Group02.RegDensity

end

/- V8 regularized-density-tightness-proof, statement SHA-256
   9d9c702cd0eb77f0ccd0f38a6eafe9253825a34837a3fa1ee42c775caaf7e7e9.
   Coordinates are the same a.e. field in L¹ and L², jointly for all integral
   horizons. ClockRoot.strip_eq identifies each measure with the open strip. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open SHEClosed.Actual.PathSpace (path path_meas ProductLp Space consistent_closed)

variable {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F : ∀ n, Filtration ℝ≥0 (m n)}
    [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
    {a γ : ℝ} {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}
    {d : ∀ n, ClockRoot.Driver (P n) (F n) a} {c : ℕ → Scheme a}
    {Z : ∀ n, Paths.Process (Ω n)} {u : ∀ n, Paths.Field (Ω n)}


theorem tail_mass {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {d : ClockRoot.Driver P F a} {c : Scheme a} {Z : Paths.Process Ω} {u : Paths.Field Ω}
    (h : SchemePath d c γ μ Z u) (T : ℕ) (r : ℝ) :
    (∫⁻ ω, SHEClosed.Conditional.mass ((Clock.spaceTime T).restrict (outside r)) (V u) ω ∂P) =
      heatTail T μ r := by
  simpa only [SHEClosed.Conditional.mass,V,SHEClosed.Actual.PathSpace.value,
    SHEClosed.Actual.Limit.slices,ENNReal.ofReal_coe_nnreal,ClockRoot.read,heatTail,heat] using
      restricted_mean h T (outside r)

theorem tight_one {T : ℕ} (ht : 0 < T) (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n)) :
    TightRV P (fun n => Y T (u n)) := by
  apply tight_approx
  intro δ hd ε hε
  have hd' := ENNReal.ofReal_pos.mpr hd
  obtain ⟨r,hr⟩ := (ENNReal.tendsto_nhds_zero.mp (uniform_tail T h) _
    (ENNReal.mul_pos hε.ne' hd'.ne')).exists
  refine ⟨_,(tight_two ht h hs).image (cut T r).continuous,fun n => ?_⟩
  have hv := pred (hs n)
  have hm : Measurable (SHEClosed.Conditional.mass ((Clock.spaceTime T).restrict (outside r)) (V (u n))) :=
    (V_meas hv).lintegral_prod_right
  have hn := (tail_mass (hs n) T r).le.trans ((le_iSup (fun i => heatTail T (ν i) r) n).trans hr)
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div hm.aemeasurable hd'.ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hd'.ne' ENNReal.ofReal_ne_top).mpr hn))
  filter_upwards [cut_error T hv (represented (hs n)) r] with ω hw
  intro he
  rw [← hw,← ofReal_norm,← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_lt he)

theorem tight_coordinate (T : ℕ) (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n)) :
    TightRV P (fun n ω => (path (u n) ω).val T) := by
  rcases Nat.eq_zero_or_pos T with rfl|ht
  · intro ε hε
    refine ⟨{0},isCompact_singleton,fun n => ?_⟩
    have he (ω : Ω n) : (path (u n) ω).val 0 = 0 := by
      apply Prod.ext <;> apply Lp.ext <;> simp [Clock.spaceTime,Filter.EventuallyEq]
    simp [he]
  exact (tight_one ht h hs).pair (tight_two ht h hs)

theorem tight_paths (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n)) :
    TightRV P (fun n => path (u n)) := by
  have ht : TightRV P (fun n ω => ((path (u n) ω).val : ProductLp)) :=
    tight_countable (fun i => tight_coordinate i h hs)
  intro ε hε
  obtain ⟨K,hK,hm⟩ := ht ε hε
  have hi : IsCompact ((fun e : Space => e.val) ⁻¹' K) :=
    consistent_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact ⟨_,hi,hm⟩

omit [∀ n, IsProbabilityMeasure (P n)] in
theorem laws_of_tight (u : ∀ n, Paths.Field (Ω n))
    (hm : ∀ n, Measurable (path (u n))) (ht : TightRV P (fun n => path (u n))) :
    IsTightMeasureSet (range (fun n => (P n).map (path (u n)))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hb⟩ := ht ε hε
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hm n) hK.measurableSet.compl]
  exact hb n

/-- Includes n-dependent regularized amplitudes, with no requirement on convergence
    of the regularizers. A power coefficient is also allowed at any index. -/
theorem regularized_density_tightness (h : Tendsto ν atTop (𝓝 μ))
    (hs : ∀ n, SchemePath (d n) (c n) γ (ν n) (Z n) (u n)) :
    (∀ n, Measurable (path (u n))) ∧
    (∀ n, SHEClosed.Actual.Limit.represents (P n) SHEClosed.Actual.PathSpace.read
      (path (u n)) (u n)) ∧
    IsTightMeasureSet (range (fun n => (P n).map (path (u n)))) := by
  have hm n := path_meas (pred (hs n)) (represented (hs n))
  exact ⟨hm,fun n => represented (hs n),laws_of_tight u hm (tight_paths h hs)⟩

end Group02.RegDensity

end

#check Group02.RegDensity.regularized_density_tightness
#check Group02.RegDensity.tight_paths
#print axioms Group02.RegDensity.errors_id
#print axioms Group02.RegDensity.errors_proj
#print axioms Group02.RegDensity.tight_errors
#print axioms Group02.RegDensity.noise_errors
#print axioms Group02.RegDensity.noise_meas
#print axioms Group02.RegDensity.tight_noise
#print axioms Group02.RegDensity.tight_paths
#print axioms Group02.RegDensity.regularized_density_tightness

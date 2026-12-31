import TriHeatClock
import Unified.Local20.JumpLimit
import Unified.DotTakeover.OriginalClock05
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open scoped InnerProductSpace
open ProbabilityTheory Unified.Stable

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem noise_root (ha : 0 < a) (hp : Paths.PredictableField F.predictable v)
    (T : ℕ) (ω : Ω) :
    Tail.clock a 0 T (Conv.integrand T 1 v) ω ^ (1/a:ℝ) ≤
      heatRadius T * accrued a v ω T ^ (1/a:ℝ) := by
  let A : Operator := ContinuousLinearMap.id ℝ Conv.Space
  have he := cost_bound (T:=T) (A:=A) ha v ω univ MeasurableSet.univ
    (ClockRoot.radius_fin T) (fun _ _ _ => ClockRoot.atom_bound ..)
  rw [Measure.restrict_univ,partRoot,Measure.restrict_univ,← clock_eq T A a hp] at he
  exact he

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem noise_expected (ha : 0 < a) (hp : Paths.PredictableField F.predictable v)
    (P : Measure Ω) (T : ℕ) :
    (∫⁻ ω, Tail.clock a 0 T (Conv.integrand T 1 v) ω ^ (1/a:ℝ) ∂P) ≤
      heatRadius T * Root P T a v := by
  rw [Root,← lintegral_const_mul' _ _ (ClockRoot.radius_fin T)]
  exact lintegral_mono (noise_root ha hp T)

theorem energy_le (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (mild : MildAt b h k T ν u v N) :
    Energy P T v ≤ heatRadius T * ν.toMeasure univ + rate T a * Root P T a (amp h k u v) := by
  have hp := pred_amp h k hu hv
  have h1 : Energy P T v ≤ ClockRoot.R P (U T ν N) := by
    apply lintegral_mono_ae
    filter_upwards [mild.mild] with ω he
    rw [← norm_two hv,eLpNorm_congr_ae he,Lp.eNorm_def]
    exact eLpNorm_mono_measure _ (le_plane T)
  refine h1.trans ((triangle ν N T).trans (add_le_add le_rfl
    ((first_moment (Conv.integrand_pred hp T 1) mild.stochastic).trans ?_)))
  rw [rate,mul_assoc]
  exact mul_le_mul_right (noise_expected (zero_lt_one.trans h.lower) hp P T) _

/-- Center the normalized Walsh integral in a Hilbert direction. The dominating
variable is the path maximum, never the expectation of the square clock. -/
theorem white_center {W : WhiteNoise P F} {H : ℝ≥0 → Ω → ℝ → Conv.Space}
    {t : ℝ≥0} {p : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 t H ω ≠ ∞}
    (j : Tail.Walsh W Conv.basis p hf N)
    (hc : (∫⁻ ω, Tail.clock 2 0 t H ω ^ ((1:ℝ)/2) ∂P) < ∞) (x : Conv.Space) :
    (∫ ω, ⟪x,N t ω⟫_ℝ ∂P) = 0 := by
  have hm := j.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  rw [lintegral_congr_ae (Tail.maximum_eq j.zero t)] at hm
  have ht := hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc)
  have hp : AEMeasurable (Tail.peak (Tail.size N) t) P :=
    (Tail.peak_meas_cadlag j.1 (fun ω => (j.2.1 ω).isCadlag) t).aemeasurable
  have hfin := ae_lt_top' hp ht.ne
  have hbound := (integrable_toReal_of_lintegral_ne_top hp ht.ne).const_mul ‖x‖
  obtain ⟨q,l,he⟩ := j.scalarize x
  let K := fun s ω z => ⟪x,Tail.window 0 t H s ω z⟫_ℝ
  let Z := localIntegral W q l
  let Y := fun n => stoppedProcess Z (energyStop K n)
  have hj := localIntegral_spec W q l
  have hY (n : ℕ) : Martingale (Y n) F P := hj.2.2.2.2 n
  have hz (n : ℕ) : (∫ ω, Real.sqrt 2 * Y n t ω ∂P) = 0 := by
    have hz' : Y n 0 = 0 := by
      funext ω
      unfold Y
      rw [stoppedProcess_eq_of_le
        (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ energyStop K n ω from bot_le)]
      exact congrFun hj.2.1 ω
    have h0 := (hY n).setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le)
      (show MeasurableSet[F 0] (univ : Set Ω) from MeasurableSet.univ)
    simp only [Measure.restrict_univ,hz'] at h0
    rw [integral_const_mul,← h0]
    simp
  have hlim : Tendsto (fun n => ∫ ω, Real.sqrt 2 * Y n t ω ∂P) atTop
      (𝓝 (∫ ω, ⟪x,N t ω⟫_ℝ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (((hY n).integrable t).const_mul _).aestronglyMeasurable) hbound ?_ ?_
    · intro n
      filter_upwards [he,hfin] with ω hw hh
      let s := min (t : WithTop ℝ≥0) (energyStop K n ω)
      have hs : s ≠ ⊤ := ((min_le_left ..).trans_lt (WithTop.coe_lt_top t)).ne
      have hs' : s.untopA ≤ t := (WithTop.untopA_le_iff hs).mpr (min_le_left ..)
      change ‖Real.sqrt 2 * Z s.untopA ω‖ ≤ ‖x‖ * (Tail.peak (Tail.size N) t ω).toReal
      rw [show Real.sqrt 2 * Z s.untopA ω = ⟪x,N s.untopA ω⟫_ℝ from (hw _).symm]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hh.ne (le_iSup₂_of_le _ hs' le_rfl)
    · filter_upwards [he,(l.isLocalizingSequence q).tendsto_top] with ω hw hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
      unfold Y
      rw [stoppedProcess_eq_of_le hn.le]
      exact hw t
  simp_rw [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem driver_center {t : ℝ≥0} {H : ℝ≥0 → Ω → ℝ → Conv.Space}
    (hp : Tail.Pred F H) (j : b.Integral Conv.basis t H N)
    (hc : (∫⁻ ω, Tail.clock a 0 t H ω ^ (1/a:ℝ) ∂P) < ∞) :
    Integrable (N t) P ∧ (∫ ω, N t ω ∂P) = 0 := by
  have hn : Integrable (N t) P :=
    ⟨(((ClockRoot.adapted j) t).mono (F.le t) le_rfl).aestronglyMeasurable,
      (first_moment hp j).trans_lt (ENNReal.mul_lt_top (factor_fin a).lt_top hc)⟩
  refine ⟨hn,Conv.basis.repr.injective ?_⟩
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      ← integral_inner hn,inner_zero_right]
  cases b with
  | white W =>
    obtain ⟨_,_,jw⟩ := j
    exact white_center jw hc _
  | @marked δ D =>
    change Tail.Jump Conv.basis D H 0 t univ N at j
    have ha := zero_lt_one.trans δ.property.1
    have h1 := Local20.compensated_center (H := fun ω s y => Tail.component Conv.basis H i s ω y)
      (Tail.component_pred Conv.basis hp i) (j.2.2 i) (by
        refine (lintegral_mono fun ω => ?_).trans_lt hc
        rw [amplitudeClock_eq]
        exact ENNReal.rpow_le_rpow
          (Tail.clock_mono ha.le (Tail.component_le Conv.basis i) 0 t ω) (by positivity))
      (show MeasurableSet[F 0] (univ : Set Ω) from MeasurableSet.univ)
    rw [Measure.restrict_univ] at h1
    exact h1.2

end SHEUnified.TriHeat
end

import CoarseExact.Compensated
import CoarseExact.PastRate
import DotL11ExactInput

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1800000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- True stopped semimartingale drift of the original coarse payoff,
assuming only the actual moving-test read (not any exponential martingale
or extra stochastic integration identity). -/
theorem actual_stopped_semimartingale (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) {n : ℕ}
    (h : MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)) :
    Martingale (fun t : ℝ≥0 => compensatedValue ((T:ℝ)+δ)
      (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n))
      (stoppedRate r γ K e R δ T X a (cut a T n))
      ((T:ℝ)+δ-min t T)) F P := by
  obtain ⟨L,hL,hread⟩ := log_of_actual ok sol hk he hd h
  have hm := driver_martingale hL (Real.exp (-start K e R δ T μ))
  have hz := matches_exp hread
  have hp := (scheme_data sol).predictable
  have hr := physical_rate ok r hp hk he hd R T n
  have mg := rate_meas sol K e R δ T n
  have hv := variation ok r hp hk he hd R T X n mg
  have hi : Integrable (Function.uncurry (stoppedRate r γ K e R δ T X a (cut a T n)))
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P) := by
    refine (integrable_prod_iff' mg).mpr ⟨hv.mono (fun _ h => h.1),?_⟩
    refine (integrable_const (factor α K e δ * (n:ℝ))).mono'
      mg.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [hv] with ω hw
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hw.2
  have hstart : ∀ᵐ ω ∂P, Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n) ((T:ℝ)+δ) ω =
    Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ)) μ := by
    filter_upwards [(scheme_data sol).initial] with ω hw
    simp [Unified.Laplace30.Coarse.stoppedValue,hw]
  have hdec := hr.remove hm hz (fun s ω => rate_price s ω n) hi hstart
  have hc := hr.compensated_martingale hm (le_add_of_nonneg_left T.coe_nonneg)
    hz (fun s ω => rate_price s ω n) hi hdec.state
    (fun s _ => actual_value_past (K:=K) (e:=e) (R:=R) (δ:=δ) sol T n s)
    (fun s _ => actual_drift_past (K:=K) (e:=e) (R:=R) (δ:=δ) sol T n s)
  simpa only [add_sub_cancel_right,Real.toNNReal_coe] using hc

/-- The exact localizer is the physical energy cut from the original
ordinary regularized solution. Its martingale compensators all refer to
the same original coarse exponential and stopped drift. -/
theorem actual_local_semimartingale (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : ∀ n, MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)) :
    (∀ n, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, cut a T n ω = T) ∧
    (∀ n, Martingale (fun t : ℝ≥0 => compensatedValue ((T:ℝ)+δ)
      (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n))
      (stoppedRate r γ K e R δ T X a (cut a T n))
      ((T:ℝ)+δ-min t T)) F P) :=
  ⟨fun n => cut_stop (scheme_data sol).predictable T n,exhausted sol T,
    fun n => actual_stopped_semimartingale ok sol hk he hd (h n)⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.actual_stopped_semimartingale
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.actual_local_semimartingale

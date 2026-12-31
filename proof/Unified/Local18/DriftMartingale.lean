import Unified.Local18.DriftPaths

/-! The compensated exponential is a true martingale for the
surviving past, under the unnormalised restriction, including when
the event has probability zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

def cutFiltration (F : Filtration ℝ≥0 m) (n : ℕ) : Filtration ℝ≥0 m :=
  ⟨fun s => F (stepIndex n (min (halfCut n) s)),
    fun _ _ h => F.mono (index_mono n (min_le_min le_rfl h)),fun _ => F.le _⟩

def windowNoise (X : Paths.Process Ω) (u : Paths.Field Ω) (α j a b R : ℝ)
    (n : ℕ) {l : ℝ} (hl : 0 < l) (s : ℝ≥0) (ω : Ω) :=
  (windowExp X a b R n l (min (halfCut n) s) ω -
   testDrift X u α j a b R n hl (min (halfCut n) s) ω -
   windowExp X a b R n l 0 ω) / l^α

omit m in
theorem noise_initial (X : Paths.Process Ω) (u : Paths.Field Ω) (α j a b R : ℝ)
    (n : ℕ) (hl : 0 < l) : windowNoise X u α j a b R n hl 0 = 0 := by
  funext ω
  simp [windowNoise,testDrift,start_zero]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem noise_path (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) :
    ∀ᵐ ω ∂P, IsCadlag (fun s => windowNoise X u p.a p.j a b R n hl s ω) := by
  filter_upwards [h.paths.cadlag,drift_path h a b R n hl] with ω hy hd
  exact ((exp_path hy a b R n hl).sub hd.isCadlag).continuous_comp
    ((continuous_id.sub (continuous_const (y := windowExp X a b R n l 0 ω))).div_const (l^p.a))

theorem noise_martingale (h : Evolution p P F (fun _ => μ) X u)
    (a b R : ℝ) (n : ℕ) (hl : 0 < l) {E : Set Ω}
    (me : MeasurableSet[F (stepIndex n 0)] E) :
    Martingale (windowNoise X u p.a p.j a b R n hl) (cutFiltration F n) (P.restrict E) := by
  let c := fun s => min (halfCut n) s
  have m0 (s) := F.mono (index_mono n (show 0 ≤ c s from bot_le))
  have sm (s) : StronglyMeasurable[F (stepIndex n (c s))]
      (windowNoise X u p.a p.j a b R n hl s) :=
    ((((window_exp_ad h.paths.adapted a b R n l (c s)).sub
      (drift_adapted h.paths p.j a b R n hl (c s))).sub
      ((window_exp_ad h.paths.adapted a b R n l 0).mono (m0 s) le_rfl)).div_const _).stronglyMeasurable
  have ix := window_exp_int (P := P) h.paths.adapted a b R n hl
  have idr (s) := drift_integrable h a b R n hl (half_le n s)
  have hi (s) : Integrable (windowNoise X u p.a p.j a b R n hl s) (P.restrict E) :=
    ((((ix (c s)).sub (idr s)).sub (ix 0)).div_const _).integrableOn
  refine ⟨sm,fun {s t} hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le (stepIndex n (c s))) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (sm s).aestronglyMeasurable).symm
  intro B hb _
  have bal := window_balance h a b R n hl (min_le_min le_rfl hst) (half_le n t)
    (hb.inter (m0 s E me))
  rw [Measure.restrict_restrict (F.le _ _ hb)]
  unfold windowNoise
  rw [integral_div,integral_div,integral_sub ((ix (min (halfCut n) s)).sub' (idr s)).integrableOn (ix 0).integrableOn,
    integral_sub ((ix (min (halfCut n) t)).sub' (idr t)).integrableOn (ix 0).integrableOn,
    integral_sub (ix _).integrableOn (idr s).integrableOn,
    integral_sub (ix _).integrableOn (idr t).integrableOn,bal]
  ring

end Unified.Local18

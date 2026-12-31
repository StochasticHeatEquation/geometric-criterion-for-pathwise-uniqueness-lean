import DotBias6.ThroughShift
open TopologicalSpace Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}



theorem white_stages_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)  :
    let Z := pinAt (ratio X Y d) T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    let σ := whiteStage Z H T
    (∀ n, IsStoppingTime F (σ n)) ∧
    (∀ n ω, σ n ω ≤ ↑T) ∧ Monotone σ ∧
    ∀ᵐ ω ∂Bias.law P Z T, ∀ᶠ n in atTop, σ n ω = ↑T := by
  intro Z H σ
  let R := whiteRelative A ξ γ X Y u v
  have hp : PredictableField F R := white_relative_pred hI.measurableSet hx hy
  have p : PredictableField F H := measurable_const.mul hp
  obtain ⟨hs,hc⟩ := white_localization_through hx hy ho hd he
  have hk (n : ℕ) : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨fun n => (hs _ (hk n)).1.min (p.isStoppingTime_energyStop n),
    fun n ω => (min_le_left ..).trans ((hs _ (hk n)).2.1 ω),stage_mono ..,?_⟩
  have hac : Bias.law P Z T ≪ P := withDensity_absolutelyContinuous _ _
  have hg (n : ℕ) := (white_shift_before_through hx hy ho hd he (hk n)).2
  filter_upwards [hc,hac.ae_le (ae_all_iff.mpr hg)] with ω hw h'
  have ht0 : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := (ht0.eventually hw).exists
  have h : pathEnergy R T ω ≠ ∞ := by
    have he : whiteCut Z T ((n:ℝ)+2) ω = ↑T := hn
    have hh : T ≤ (whiteCut Z T ((n:ℝ)+2) ω).untopA := by rw [he];exact le_rfl
    exact (h' n T hh).1
  have hf : pathEnergy H T ω ≠ ∞ := (read_two p T ω).mp
    (((read_two hp T ω).mpr h).const_mul (√2))
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hw,eventually_ge_atTop N] with n hx hn
  have he : (T:WithTop ℝ≥0) ≤ energyStop H n ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hs,hns⟩
    exact hns.not_ge ((pathEnergy_mono H ω hs.le).trans
      (hN.le.trans (Nat.cast_le.mpr hn)))
  exact (congrArg (fun r => min r (energyStop H n ω)) hx).trans (min_eq_left he)

theorem white_scalar_probe_through    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r ≤ T, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (pinAt (ratio X Y d) T) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hu : σ ≤ energyStop H n) (a : ℝ) :
    let Z := pinAt (ratio X Y d) T
    let Q := Bias.law P Z T
    let J := whiteShiftField (whiteRelative A ξ γ X Y u v)
    Martingale (stoppedProcess (scalarProbe W p l J a) σ) F Q := by
  intro Z Q J
  obtain ⟨j,f,heq⟩ := white_log_cut_through hx hy ho hd he hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization_through hx hy ho hd he).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω :=
    hZ.mono fun ω g r hr => (one_div_pos.mpr (zero_lt_one.trans hk)).trans_le
      (g r (hr.trans (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))).1
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio_through hx hy ho hd he
  have ha : Global P (stopField σ H) := by
    rw [← stopField_stopField hu]
    exact stopField_memLp hσ (p.memLp_energyStop n)
  have hb : ∀ t ω, pathEnergy (stopField σ H) t ω ≠ ∞ :=
    fun t ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap H n hu t ω)
  have hh : LocallySquareIntegrable P (stopField σ H) := fun t => ae_of_all _ (hb t)
  obtain ⟨hw,he'⟩ := pair_density W j f (p.stopField hσ) hh
    (fun t ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap J n hn t ω))
    hb (energy_real_cap J n hn) (energy_real_cap H n hu) a hσ
  refine weighted_stop_transfer hm hp' hzero hc hσ ht hp hw ?_
  filter_upwards [hp,heq,he',probe_stop_agree W p l hσ hh ha] with ω h g e h' t
  let r := timeCap (σ ω) t
  have hr : (r:WithTop ℝ≥0) ≤ σ ω := by unfold r; rw [cap_coe];exact min_le_right ..
  have hr' : r ≤ (σ ω).untopA :=
    WithTop.untopA_mono ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne (min_le_right ..)
  refine (e r).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (congrArg exp (g r hr').symm).trans (Real.exp_log (h r hr'))
  · change _ = scalarProbe W p l J a r ω
    have hq : energy (stopField σ H) r ω = energy H r ω := by
      change realEnergy (stopField σ H) r ω = realEnergy H r ω
      rw [realEnergy_stopField,stoppedProcess_eq_of_le hr]
    rw [scalarProbe,shiftedScalar,cov_stop_both _ _ hr,hq]
    exact congrArg (fun x => exp (a*(x-cov H J r ω)-a^2*energy H r ω/2)) (h' t)

#print axioms white_stages_through
#print axioms white_scalar_probe_through
end DotBias6

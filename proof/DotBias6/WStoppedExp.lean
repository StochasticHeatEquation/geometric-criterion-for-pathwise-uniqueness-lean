import DotBias6.WPair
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



theorem probe_stop_agree (W : WhiteNoise P F) (p : PredictableField F H)
    (l : LocallySquareIntegrable P H) (hσ : IsStoppingTime F σ)
    (f : LocallySquareIntegrable P (stopField σ H))
    (hb : Global P (stopField σ H)) :
    ∀ᵐ ω ∂P, ∀ t, localIntegral W (p.stopField hσ) f (timeCap (σ ω) t) ω =
      localIntegral W p l (timeCap (σ ω) t) ω := by
  have he (t) : stoppedProcess (localIntegral W (p.stopField hσ) f) σ t =ᵐ[P]
      stoppedProcess (localIntegral W p l) σ t := by
    have h0 := stopped_localIntegral_ae W (p.stopField hσ) f hσ (stopField_memLp hσ hb) t
    have h1 := stopped_localIntegral_ae W p l hσ hb t
    have hh : integralUpTo W ((p.stopField hσ).stopField hσ) (stopField_memLp hσ hb) t =
        integralUpTo W (p.stopField hσ) hb t := by
      congr 1
      exact stopField_stopField (τ := σ) (σ := σ) le_rfl
    rw [hh] at h0
    exact h0.trans h1.symm
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq ℝ≥0 n)] with ω hw
  have h := Continuous.ext_on (denseRange_denseSeq ℝ≥0)
    (path_stop ((localIntegral_spec W (p.stopField hσ) f).1.1 ω) σ)
    (path_stop ((localIntegral_spec W p l).1.1 ω) σ)
    (by rintro _ ⟨n,rfl⟩;exact hw n)
  exact fun t => congrFun h t

def shiftedScalar (W : WhiteNoise P F) (p : PredictableField F H)
    (l : LocallySquareIntegrable P H) (J : Theory05.Walsh.Field Ω) (t : ℝ≥0) (ω : Ω) :=
  localIntegral W p l t ω - cov H J t ω

def scalarProbe (W : WhiteNoise P F) (p : PredictableField F H)
    (l : LocallySquareIntegrable P H) (J : Theory05.Walsh.Field Ω) (a : ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  exp (a*shiftedScalar W p l J t ω - a^2*energy H t ω/2)

omit m in
theorem cov_stop_both (H J : Theory05.Walsh.Field Ω) {ω : Ω}
    (h : (t:WithTop ℝ≥0) ≤ σ ω) :
    cov (stopField σ H) (stopField σ J) t ω = cov H J t ω := by
  rw [cov_stop_before _ _ h]
  have he (G K : Theory05.Walsh.Field Ω) : cov G K t ω = cov K G t ω := by
    simp only [cov,mul_comm (readAt G ω _) (readAt K ω _)]
  rw [he,cov_stop_before _ _ h,he]

theorem white_scalar_probe    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (ratio X Y d) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n)
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (hu : σ ≤ energyStop H n) (a : ℝ) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let J := whiteShiftField (whiteRelative A ξ γ X Y u v)
    Martingale (stoppedProcess (scalarProbe W p l J a) σ) F Q := by
  intro Z Q J
  obtain ⟨j,f,heq⟩ := white_log_cut hx hy ho hd he T hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω :=
    hZ.mono fun ω g r hr => (one_div_pos.mpr (zero_lt_one.trans hk)).trans_le
      (g r (hr.trans (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))).1
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio hx hy ho hd he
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

#print axioms probe_stop_agree
#print axioms white_scalar_probe
end DotBias6

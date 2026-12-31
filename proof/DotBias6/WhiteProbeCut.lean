import DotBias6.WhiteNoiseCut
import DotBias6.WhiteQPaths
import DotBias6.WhiteTail
import Unified.Theory05.ProductJoint
import Unified.Local16.Relative
import Unified.Theory05.WalshApplication
import Unified.Theory05.GridIto

open Theory05.Walsh Theory05.Levy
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
theorem white_probe_cut    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (ratio X Y d) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n)
    (B : Fin ι → NoiseSet) (b : Fin ι → ℝ) (a : ℝ) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    Martingale (stoppedProcess
      (probe (project (Theory05.Walsh.shifted W B H) b) (quad (clock B) b) a) σ) F Q := by
  intro Z Q H
  let J := stopField σ H
  obtain ⟨j,f,heq⟩ := white_log_cut hx hy ho hd he T hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω :=
    hZ.mono fun ω g r hr => (one_div_pos.mpr (zero_lt_one.trans hk)).trans_le
      (g r (hr.trans (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))).1
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio hx hy ho hd he

  have hf (t ω) : pathEnergy J t ω ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap H n hn t ω)
  have hg := Tilt.exponential B j f W (scalar W) regular hf (energy_real_cap H n hn)
    T (Tilt.cap_likelihood W j f (ends_stop H ht)) b a
  let D := cap (likelihood W j f) T
  let M := Theory05.Walsh.shifted W B H
  let N := Theory05.Walsh.shifted W B J
  have hd' : ∀ᵐ ω ∂P, ∀ t, let r := timeCap (σ ω) t
      D r ω = Z r ω ∧ ∀ i, N i r ω = M i r ω := by
    filter_upwards [hp,heq] with ω h g t
    let r := timeCap (σ ω) t
    have hr : (r:WithTop ℝ≥0) ≤ σ ω := by unfold r; rw [cap_coe];exact min_le_right ..
    have hr' : r ≤ (σ ω).untopA :=
      WithTop.untopA_mono ((ht ω).trans_lt (WithTop.coe_lt_top T)).ne (min_le_right ..)
    refine ⟨?_,fun i => congrArg (fun x => observations W B i r ω - x)
      (cov_stop_before (mask (B i)) H hr)⟩
    change likelihood W j f (min r T) ω = Z r ω
    rw [min_eq_left (WithTop.coe_le_coe.mp (hr.trans (ht ω)))]
    exact (congrArg exp (g r hr').symm).trans (Real.exp_log (h r hr'))

  have hz : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := by
    filter_upwards [realEnergy_regular j f] with ω h
    exact (((localIntegral_spec W j f).1.1 ω).sub (h.2.2.div_const 2)).rexp.comp
      (continuous_id.min continuous_const)
  have hu (i) : ∀ᵐ ω ∂P, Continuous (fun t => N i t ω) := by
    filter_upwards [(cov_regular regular (mask_pred F (B i)) j (mask_local F P (B i)) f).2]
      with ω h
    exact ((localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).1.1 ω).sub h
  have hv : ∀ᵐ ω ∂P, Continuous (fun t => D t ω * probe (project N b) (quad (clock B) b) a t ω) := by
    filter_upwards [hz,ae_all_iff.mpr hu] with ω h g
    have hproj : Continuous (fun t => project N b t ω) := by
      unfold project
      exact continuous_finsetSum _ fun i _ => (g i).const_mul _
    exact h.mul ((hproj.const_mul a).sub (((clock_continuous W B b).const_mul (a^2)).div_const 2)).rexp
  refine weighted_stop_transfer hm hp' hzero hc hσ ht hp (Grid.sample hg hv hσ) ?_
  filter_upwards [hd'] with ω h t
  let r := timeCap (σ ω) t
  have H' : project N b r ω = project M b r ω :=
    Finset.sum_congr rfl (fun i _ => congrArg (b i * ·) ((h t).2 i))
  exact congrArg₂ (· * ·) (h t).1 (congrArg
    (fun z => exp (a * z - a^2 * quad (clock B) b r / 2)) H')

#print axioms white_probe_cut
end DotBias6

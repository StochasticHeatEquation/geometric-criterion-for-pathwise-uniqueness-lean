import DotBias6.WhiteProduct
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

def NoiseCut (F : Filtration ℝ≥0 m) (Q : Measure Ω)
    (M : Fin ι → ℝ≥0 → Ω → ℝ) (B : Fin ι → NoiseSet) (σ : Ω → WithTop ℝ≥0) : Prop :=
  (∀ i, Martingale (stoppedProcess (M i) σ) F Q) ∧ ∀ i k,
  Martingale (stoppedProcess (fun r ω => M i r ω * M k r ω - clock B i k r) σ) F Q

theorem white_noise_cut    (hx : WhitePath W (.regularized ξ hξ A hI hB hFull) γ μ X u)
    (hy : WhitePath W (.regularized ξ hξ A hI hB hFull) γ ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (he : (μ.mass : ℝ) - (ν.mass : ℝ) = d) (T : ℝ≥0)
    {k : ℝ} (hk : 1 < k) (hσ : IsStoppingTime F σ)
    (hs : σ ≤ whiteCut (ratio X Y d) T k) (n : ℕ)
    (hn : σ ≤ energyStop (whiteShiftField (whiteRelative A ξ γ X Y u v)) n)
    (B : Fin ι → NoiseSet) :
    let Z := ratio X Y d
    let Q := Bias.law P Z T
    let H := whiteShiftField (whiteRelative A ξ γ X Y u v)
    NoiseCut F Q (Theory05.Walsh.shifted W B H) B σ := by
  intro Z Q H
  let J := stopField σ H
  obtain ⟨j,f,heq⟩ := white_log_cut hx hy ho hd he T hk hσ hs n hn
  obtain ⟨_,hT,hZ,_⟩ := (white_localization hx hy ho hd he T).1 k hk
  have ht (ω) : σ ω ≤ ↑T := (hs ω).trans (hT ω)
  have hp : ∀ᵐ ω ∂P, ∀ r ≤ (σ ω).untopA, 0 < Z r ω :=
    hZ.mono fun ω g r hr => (one_div_pos.mpr (zero_lt_one.trans hk)).trans_le
      (g r (hr.trans (WithTop.untopA_mono ((hT ω).trans_lt (WithTop.coe_lt_top T)).ne (hs ω)))).1
  obtain ⟨hm,hp',hzero,_,hc⟩ := white_ratio hx hy ho hd he
  obtain ⟨hu,hv⟩ := noise_product W B j f hσ (ends_stop H ht)
    (fun t ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (stop_energy_cap H n hn t ω))
    (fun t _ => energy_real_cap H n hn t)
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
  refine ⟨fun i => weighted_stop_transfer hm hp' hzero hc hσ ht hp (hu i) ?_,
    fun i l => weighted_stop_transfer hm hp' hzero hc hσ ht hp (hv i l) ?_⟩
  · filter_upwards [hd'] with ω h t
    exact congrArg₂ (· * ·) (h t).1 ((h t).2 i)
  · filter_upwards [hd'] with ω h t
    exact congrArg₂ (· * ·) (h t).1 (congrArg (fun x => x - clock B i l (timeCap (σ ω) t))
      (congrArg₂ (· * ·) ((h t).2 i) ((h t).2 l)))

#print axioms white_noise_cut
end DotBias6

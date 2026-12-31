import DotBias6.WhiteLocalL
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

omit m in
theorem cov_stop_before (G H : Theory05.Walsh.Field Ω) {ω : Ω} (hr : (t:WithTop ℝ≥0) ≤ σ ω) :
    cov G (stopField σ H) t ω = cov G H t ω := by
  unfold cov
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=(t:ℝ))))]
    with z hz
  have h : z.1 ∈ Ioc (0:ℝ) t := hz
  have hle := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h.2)).trans hr
  unfold readAt
  rw [stopField,if_pos ⟨Real.toNNReal_pos.mpr h.1,hle⟩]

theorem noise_product (W : WhiteNoise P F) (B : Fin ι → NoiseSet)
    (j : PredictableField F J) (f : LocallySquareIntegrable P J)
    (hσ : IsStoppingTime F σ) (hT : Tilt.Ends J T)
    (hf : ∀ t ω, pathEnergy J t ω ≠ ∞)
    {D : ℝ} (hb : ∀ t ≤ T, ∀ ω, energy J t ω ≤ D) :
    let Z := cap (likelihood W j f) T
    let M := Theory05.Walsh.shifted W B J
    (∀ i, Martingale (stoppedProcess (fun t ω => Z t ω * M i t ω) σ) F P) ∧
    ∀ i k, Martingale (stoppedProcess (fun t ω =>
      Z t ω * (M i t ω * M k t ω - clock B i k t)) σ) F P := by
  intro Z M
  have hj := joint_of_scalar W j f (scalar W) B
  have hl := Joint.exponentials W j f hj regular Grid.real_ito T
  have hm := (true_density W j f T hb hl).1
  obtain ⟨ha,hc⟩ := products_at W j f B (scalar W) regular hT hf hb hm hσ
  have hz : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [realEnergy_regular j f] with ω h
    exact (((localIntegral_spec W j f).1.1 ω).sub (h.2.2.div_const 2)).rexp.comp
      (continuous_id.min continuous_const)
  have hu (i) : ∀ᵐ ω ∂P, Continuous (fun t => M i t ω) := by
    filter_upwards [(cov_regular regular (mask_pred F (B i)) j (mask_local F P (B i)) f).2]
      with ω h
    exact ((localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).1.1 ω).sub h
  have hq (i k) : Continuous (clock B i k) := by
    obtain ⟨ω,h⟩ := (cov_regular regular (mask_pred F (B i)) (mask_pred F (B k))
      (mask_local F P (B i)) (mask_local F P (B k))).2.exists
    simpa only [cov_mask B i k] using h
  have stop (Y : ℝ≥0 → Ω → ℝ)
      (hy : Martingale (fun t ω => Z t ω * stoppedProcess Y σ t ω) F P)
      (hy' : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
      Martingale (stoppedProcess (fun t ω => Z t ω * Y t ω) σ) F P := by
    have eq : stoppedProcess (fun t ω => Z t ω * Y t ω) σ =
        stoppedProcess (fun t ω => Z t ω * stoppedProcess Y σ t ω) σ := by
      funext t ω
      change Z (timeCap (σ ω) t) ω * Y (timeCap (σ ω) t) ω =
        Z (timeCap (σ ω) t) ω * stoppedProcess Y σ (timeCap (σ ω) t) ω
      rw [stoppedProcess_eq_of_le (show ↑(timeCap (σ ω) t) ≤ σ ω by
        rw [cap_coe];exact min_le_right ..)]
    rw [eq]
    refine Grid.sample hy ?_ hσ
    filter_upwards [hz,hy'] with ω h g using h.mul (path_stop g _)
  refine ⟨fun i => stop _ (ha i) (hu i),fun i k => stop _ (hc i k) ?_⟩
  filter_upwards [hu i,hu k] with ω g h using (g.mul h).sub (hq i k)

#print axioms noise_product
#print axioms cov_stop_before
end DotBias6

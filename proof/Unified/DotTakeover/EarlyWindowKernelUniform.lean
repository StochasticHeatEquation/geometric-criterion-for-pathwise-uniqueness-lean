import Unified.DotTakeover.EarlyWindowStoppedInput

/-! Uniformity in the gain bound as well as the grid. Use the fixed-grid
entropy inequality before choosing G, the data sequence, or h and u. -/
noncomputable section
universe uΩ
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open SHEUnified.G20Exact.Entropy (Time H terminal)
open G23.JointLaw (path path_meas path_agrees Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
open Unified.Local16.Bias
attribute [local instance] EarlyWindowPoly.SampleLaw.m EarlyWindowPoly.SampleLaw.pProb EarlyWindowPoly.SampleLaw.qProb SHEUnified.R2B.weak_borel
  SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1400000

/-- The TV error of the stopped law. This term has no dependence on t,x,h,u. -/
theorem remainder_nonneg {G : ℝ} (hG : 0 < G) (K : ℝ) : 0 ≤ DotBias6.remainder G K := by
  unfold DotBias6.remainder
  split
  · rename_i h
    have : 0 < K := by linarith
    positivity
  · norm_num

/-- At a fixed small u take the finitely many deterministic-start limsups
first. No uniform rate in u for their convergence is needed. -/
theorem kernel_uniform {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] {σ COrd α : ℝ} (ha : 1 < α)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hCOrd : 0 ≤ COrd) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ G : ℝ, 0 < G →
    ∀ h u k H0 c0 C0 : ℝ, 0 < u → u ≤ h → h ≤ 1/4 → 1 ≤ H0 → 0 < c0 → 0 < C0 →
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0) (c+1)
      ∀ S : ℕ → EarlyWindowPoly.SampleLaw.{uΩ}, ∀ Q : ℕ → FM → ProbabilityMeasure (Joint E), ∀ K : ℕ → ℝ,
      (∀ n, H (S n).P ((S n).D terminal) ≤ DotBias6.lowConstant α * (1+G)) →
      (∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A + DotBias6.remainder G (K n)) →
      (∀ n, IsKernel (Q n)) →
      (∀ v : ℝ≥0, u ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
          COrd*(u/((v:ℝ)+u))^σ) →
      (∀ n N, u ≤ dyad N → dyad N < 2*u →
        RestartReadIdentity (S n).P (S n).F (S n).Y
          (fun j μ => ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q n μ)))
          h u k c C N) →
      ∀ᶠ n in atTop, EarlyWindowPoly.sampledBracket (S n) h u k H0 c0 C0 ≤
        M*(1+G)*u^σ + DotBias6.remainder G (K n) := by
  obtain ⟨M,hM,step⟩ := early_window_fixed.{uΩ} hσ hσ1 (show 1 ≤ COrd+1 by linarith)
  let B := DotBias6.lowConstant α
  have hB : 0 ≤ B := by
    have hp := DotBias6.price_pos (show 0 < Real.log 2 / 2 by positivity)
    unfold B DotBias6.lowConstant
    positivity
  refine ⟨M*(1+B), by positivity, ?_⟩
  intro G hG h u k H0 c0 C0 hu huh hh hH hc hC c C S Q K ent tv hQ ordinary restart
  obtain ⟨N,hNu,hN⟩ := dyad_last hu (by linarith)
  let R := fun n j μ =>
    ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q n μ))
  have mR n j : Measurable (R n j) := terminal_barPsi_meas (Q n) (hQ n) hu k c C _
  have prob n j μ : 0 ≤ R n j μ ∧ R n j μ ≤ 1 :=
    ⟨OrdinaryWindowActual.real_average_nonneg _ _ _ _ _,
      OrdinaryWindowActual.real_average_le_one hu _ _ _ _⟩
  have hord (j : ℕ) (hj : j ≤ N) : limsup (fun n => ⨆ μ, R n j μ) atTop ≤
      COrd*(u/(u+dyad j))^σ := by
    have hdyad : (((dyad j).toNNReal:ℝ≥0):ℝ) = dyad j := Real.coe_toNNReal _ (dyad_pos j).le
    simpa only [R,hdyad,add_comm (dyad j) u] using ordinary (dyad j).toNNReal
      (by rw [hdyad]; exact dyad_start_ge hNu hj) (by rw [hdyad]; exact dyad_le_half j)
  have hev := uniform_ordinary_caps hσ hCOrd hu N R prob hord
  filter_upwards [hev] with n hn
  have he := step (S n).P (S n).Q (S n).Qs (S n).mart (S n).nn (S n).mean (S n).law
    (S n).entropy (B*(1+G)) (by positivity) (S n).entropy_mono (S n).entropy_nonneg (ent n)
    (DotBias6.remainder G (K n)) (remainder_nonneg hG _) (tv n)
    (S n).Y (S n).ad (S n).joint h u k H0 c0 C0 hu huh hh hH hc hC
    N hNu hN (R n) (fun j _ => mR n j) hn (restart n N hNu hN)
  rw [EarlyWindowPoly.earlyBracket_eq (S n) h u k H0 c0 C0 N] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.le σ)) le_rfl)
  rw [mul_assoc M (1+B)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hM

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.kernel_uniform

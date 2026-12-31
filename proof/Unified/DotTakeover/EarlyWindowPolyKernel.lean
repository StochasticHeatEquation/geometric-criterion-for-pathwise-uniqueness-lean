import Unified.DotTakeover.EarlyWindowPolyFinal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindowPoly
open Unified.DotTakeover.EarlyWindow
universe u
open SHEUnified.G20Exact.Entropy (Time terminal H)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage real_average_nonneg real_average_le_one)
open G23.JointLaw (Joint IsKernel)
attribute [local instance] SampleLaw.m SampleLaw.pProb SampleLaw.qProb SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def sampledBracket (S : SampleLaw.{u}) (h u k H0 c0 C0 : ℝ) : ℝ :=
  ∫ t in sampleTimes, ∫ x in sampleCenters,
    S.Q.real {w | favorable u k H0 c0 C0 x (S.Y (clampTime (t-h+u)) w)}

theorem earlyBracket_eq (S : SampleLaw.{u}) (h u k H0 c0 C0 : ℝ) (N : ℕ) :
    earlyBracket S.Q S.Y h u k H0 c0 C0 N = sampledBracket S h u k H0 c0 C0 := by
  simp only [earlyBracket,sampledBracket,readTime,scale,if_neg (Nat.not_succ_le_self N),sub_zero]

/-- Apply the actual strong canonical law kernels' ordinary-window estimate
at the finite list of deterministic lags. The only remaining continuation
input is the actual conditional restart expectation of that same law.
The conclusion is the manuscript's physical bracket at fixed grid. -/
theorem early_window_kernel_sequence {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PseudoMetrizableSpace E]
    {σ C0 B0 G : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hG : 0 ≤ G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h u k H0 c0 C0' : ℝ, 0 < u → u ≤ h → h ≤ 1/4 → 1 ≤ H0 → 0 < c0 → 0 < C0' →
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0') (c+1)
      ∀ S : ℕ → SampleLaw.{u}, ∀ Q : ℕ → FM → ProbabilityMeasure (Joint E), ∀ e : ℕ → ℝ,
      (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ n, H (S n).P ((S n).D terminal) ≤ B0*(1+G)) →
      (∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n) →
      (∀ n, IsKernel (Q n)) →
      (∀ v : ℝ≥0, u ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
          C0*(u/(u+(v:ℝ)))^σ) →
      (∀ n N, u ≤ dyad N → dyad N < 2*u →
        RestartReadIdentity (S n).P (S n).F (S n).Y
          (fun j μ => ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q n μ)))
          h u k c C N) →
      ∀ᶠ n in atTop, sampledBracket (S n) h u k H0 c0 C0' ≤ M*(1+G)*u^σ+e n := by
  obtain ⟨M,hM,estimate⟩ := early_window_sequence hσ hσ1 hC0 hB0 hG
  refine ⟨M,hM,?_⟩
  intro h u k H0 c0 C0' hu huh hh hH hc hC c C S Q e he hlim ent tv hQ ordinary restart
  obtain ⟨N,hNu,hN⟩ := dyad_last hu (by linarith)
  let R := fun n j μ => ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q n μ))
  have mR n j : Measurable (R n j) := terminal_barPsi_meas (Q n) (hQ n) hu k c C _
  have prob n j μ : 0 ≤ R n j μ ∧ R n j μ ≤ 1 :=
    ⟨real_average_nonneg _ _ _ _ _,real_average_le_one hu _ _ _ _⟩
  have hord (j : ℕ) (hj : j ≤ N) : limsup (fun n => ⨆ μ, R n j μ) atTop ≤
      C0*(u/(u+dyad j))^σ := by
    have hdyad : (((dyad j).toNNReal:ℝ≥0):ℝ) = dyad j := Real.coe_toNNReal _ (dyad_pos j).le
    simpa only [R,hdyad] using ordinary (dyad j).toNNReal
      (by rw [hdyad]; exact dyad_start_ge hNu hj) (by rw [hdyad]; exact dyad_le_half j)
  have hev := estimate h u k H0 c0 C0' hu huh hh hH hc hC N hNu hN S R e he hlim ent tv mR prob hord
    (fun n => restart n N hNu hN)
  filter_upwards [hev] with n hn
  rwa [← earlyBracket_eq (S n) h u k H0 c0 C0' N]

end Unified.DotTakeover.EarlyWindowPoly
#print axioms Unified.DotTakeover.EarlyWindowPoly.early_window_kernel_sequence
#check @Unified.DotTakeover.EarlyWindowPoly.early_window_kernel_sequence

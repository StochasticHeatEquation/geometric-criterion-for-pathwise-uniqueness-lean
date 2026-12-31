import Unified.DotTakeover.EarlyWindowFinal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindowPoly
open Unified.DotTakeover.EarlyWindow
universe u
open SHEUnified.G20Exact.Entropy (Time H terminal)

/-- Each approximation may live on its own original filtered probability
space. The likelihood, entropy and TV data are exactly the low-entropy output. -/
structure SampleLaw where
  Ω : Type u
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pProb : IsProbabilityMeasure P]
  Q : Measure Ω
  [qProb : IsProbabilityMeasure Q]
  Qs : Measure Ω
  F : Filtration Time m
  D : Time → Ω → ℝ
  Y : Time → Ω → FM
  mart : Martingale D F P
  nn : ∀ r, 0 ≤ᵐ[P] D r
  mean : ∀ r, (∫ w, D r w ∂P) = 1
  law : Qs = P.withDensity (fun w => ENNReal.ofReal (D terminal w))
  entropy : ∀ r, Integrable (fun w => D r w*Real.log (D r w)) P
  entropy_mono : Monotone (fun r => H P (D r))
  entropy_nonneg : ∀ r, 0 ≤ H P (D r)
  ad : Adapted F Y
  joint : Measurable (Function.uncurry Y)

attribute [local instance] SampleLaw.m SampleLaw.pProb SampleLaw.qProb

/-- Early-window at each fixed sampling grid, with genuine uniform-in-start
ordinary-window limit and stopped-law entropy/TV. The explicit restart
identity is the deterministic continuation projection of strong regularization.
No conditional entropy, dyadic rate, or bracket inequality is assumed. -/
theorem early_window_sequence {σ C0 B0 G : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hG : 0 ≤ G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h u k H0 c0 C0' : ℝ, 0 < u → u ≤ h → h ≤ 1/4 → 1 ≤ H0 → 0 < c0 → 0 < C0' →
      ∀ N : ℕ, u ≤ dyad N → dyad N < 2*u →
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0') (c+1)
      ∀ S : ℕ → SampleLaw.{u}, ∀ R : ℕ → ℕ → FM → ℝ, ∀ e : ℕ → ℝ,
        (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
        (∀ n, H (S n).P ((S n).D terminal) ≤ B0*(1+G)) →
        (∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n) →
        (∀ n j, Measurable (R n j)) →
        (∀ n j μ, 0 ≤ R n j μ ∧ R n j μ ≤ 1) →
        (∀ j ≤ N, limsup (fun n => ⨆ μ : FM, R n j μ) atTop ≤ C0*(u/(u+dyad j))^σ) →
        (∀ n, RestartReadIdentity (S n).P (S n).F (S n).Y (R n) h u k c C N) →
        ∀ᶠ n in atTop, earlyBracket (S n).Q (S n).Y h u k H0 c0 C0' N ≤ M*(1+G)*u^σ+e n := by
  obtain ⟨M,hM,estimate⟩ := early_window_fixed hσ hσ1 (show 1 ≤ C0+1 by linarith)
  refine ⟨M*(1+B0),by positivity,?_⟩
  intro h u k H0 c0 C0' hu huh hh hH hc hC N hNu hN c C S R e he hlim hent htv mR prob ordinary restart
  have hev := uniform_ordinary_caps hσ hC0 hu N R prob ordinary
  filter_upwards [hev] with n hn
  have h := estimate (S n).P (S n).Q (S n).Qs (S n).mart (S n).nn (S n).mean (S n).law
    (S n).entropy (B0*(1+G)) (by positivity) (S n).entropy_mono (S n).entropy_nonneg (hent n)
    (e n) (he n) (htv n) (S n).Y (S n).ad (S n).joint h u k H0 c0 C0' hu huh hh hH hc hC
    N hNu hN (R n) (fun j _ => mR n j) hn (restart n)
  refine h.trans ?_
  have hG' : 1+B0*(1+G) ≤ (1+B0)*(1+G) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' hM) (Real.rpow_nonneg hu.le σ)]

end Unified.DotTakeover.EarlyWindowPoly
#print axioms Unified.DotTakeover.EarlyWindowPoly.early_window_sequence
#check @Unified.DotTakeover.EarlyWindowPoly.early_window_sequence

import Unified.DotTakeover.EarlyWindowTimeRestart
import Unified.DotTakeover.EarlyWindowPolyKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindowPoly
open Unified.DotTakeover.EarlyWindow
universe u
open SHEUnified.G20Exact.Entropy (Time H terminal)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
attribute [local instance] SampleLaw.m SampleLaw.pProb SampleLaw.qProb SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def WhiteSampleActual (S : SampleLaw.{u}) (b : Fixed 2) (γ : ℝ) : Prop :=
  ∃ (F : Filtration ℝ≥0 S.m) (_ : F.IsComplete S.P) (_ : F.IsRightContinuous)
    (W : WhiteNoise S.P F) (X : Paths.Process S.Ω) (u : Paths.Field S.Ω) (μ : FM),
    WhitePath W b.scheme γ μ X u ∧ S.F = restrictFiltration F ∧
    ∀ᵐ w ∂S.P, ∀ t, S.Y t w = restrictPath X t w

/-- The manuscript early-window bound for the original actual Gaussian
regularized paths. Only the original ordinary-window and low-entropy
bounds remain inputs; the deterministic restart identity is now derived. -/
theorem white_early_window_actual_sequence {γ σ C0 B0 G : ℝ} (ha : RootAux.Admissible 2 γ)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hG : 0 ≤ G) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h u H0 c0 C0' : ℝ, 0 < u → u ≤ h → h ≤ 1/4 → 1 ≤ H0 → 0 < c0 → 0 < C0' →
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0') (c+1)
      ∀ S : ℕ → SampleLaw.{u}, ∀ bseq : ℕ → Fixed 2, ∀ Q : ℕ → FM → ProbabilityMeasure (Joint WhiteData),
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ n, H (S n).P ((S n).D terminal) ≤ B0*(1+G)) →
      (∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n) →
      (∀ n, IsKernel (Q n)) →
      (∀ n μ R, WhiteLaw.{0} (bseq n).regular γ μ R → R = Q n μ) →
      (∀ n, WhiteSampleActual (S n) (bseq n) γ) →
      (∀ v : ℝ≥0, u ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
          C0*(u/(u+(v:ℝ)))^σ) →
      ∀ᶠ n in atTop, sampledBracket (S n) h u k H0 c0 C0' ≤ M*(1+G)*u^σ+e n := by
  intro k
  obtain ⟨M,hM,base⟩ := early_window_kernel_sequence (E:=WhiteData) hσ hσ1 hC0 hB0 hG
  refine ⟨M,hM,?_⟩
  intro h u H0 c0 C0' hu huh hh hH hc hC c C S bseq Q e he hlim ent tv hQ huQ actual ordinary
  apply base h u k H0 c0 C0' hu huh hh hH hc hC S Q e he hlim ent tv hQ ordinary
  intro n N hNu hN
  obtain ⟨F,hFc,hFr,W,X,u',μ,sol,hF,hY⟩ := actual n
  letI := hFc
  letI := hFr
  rw [hF]
  exact restart_read_congr_version hY (white_restart_reads (bseq n) ha sol (Q n) (huQ n) hu huh hh N)

def MarkedSampleActual (δ : Stable.Index) (S : SampleLaw.{u}) (b : Fixed δ.val) (γ : ℝ) : Prop :=
  ∃ (F : Filtration ℝ≥0 S.m) (_ : F.IsComplete S.P) (_ : F.IsRightContinuous)
    (D : Stable.MarkedPRM δ S.P F) (X : Paths.Process S.Ω) (u : Paths.Field S.Ω) (μ : FM),
    MarkedPath D b.scheme γ μ X u ∧ S.F = restrictFiltration F ∧
    ∀ᵐ w ∂S.P, ∀ t, S.Y t w = restrictPath X t w

/-- The manuscript early-window bound for the original actual marked stable
regularized paths. Only the original ordinary-window and low-entropy
bounds remain inputs; the deterministic restart identity is now derived. -/
theorem marked_early_window_actual_sequence (δ : Stable.Index) {γ σ C0 B0 G : ℝ} (ha : RootAux.Admissible δ.val γ)
    (hσ : 0 < σ) (hσ1 : σ < 1) (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hG : 0 ≤ G) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h u H0 c0 C0' : ℝ, 0 < u → u ≤ h → h ≤ 1/4 → 1 ≤ H0 → 0 < c0 → 0 < C0' →
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0') (c+1)
      ∀ S : ℕ → SampleLaw.{u}, ∀ bseq : ℕ → Fixed δ.val, ∀ Q : ℕ → FM → ProbabilityMeasure (Joint MarkedData),
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ n, H (S n).P ((S n).D terminal) ≤ B0*(1+G)) →
      (∀ n A, MeasurableSet A → (S n).Q.real A ≤ (S n).Qs.real A+e n) →
      (∀ n, IsKernel (Q n)) →
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ R → R = Q n μ) →
      (∀ n, MarkedSampleActual δ (S n) (bseq n) γ) →
      (∀ v : ℝ≥0, u ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
          C0*(u/(u+(v:ℝ)))^σ) →
      ∀ᶠ n in atTop, sampledBracket (S n) h u k H0 c0 C0' ≤ M*(1+G)*u^σ+e n := by
  intro k
  obtain ⟨M,hM,base⟩ := early_window_kernel_sequence (E:=MarkedData) hσ hσ1 hC0 hB0 hG
  refine ⟨M,hM,?_⟩
  intro h u H0 c0 C0' hu huh hh hH hc hC c C S bseq Q e he hlim ent tv hQ huQ actual ordinary
  apply base h u k H0 c0 C0' hu huh hh hH hc hC S Q e he hlim ent tv hQ ordinary
  intro n N hNu hN
  obtain ⟨F,hFc,hFr,D,X,u',μ,sol,hF,hY⟩ := actual n
  letI := hFc
  letI := hFr
  rw [hF]
  exact restart_read_congr_version hY (marked_restart_reads δ (bseq n) ha sol (Q n) (huQ n) hu huh hh N)

end Unified.DotTakeover.EarlyWindowPoly
#print axioms Unified.DotTakeover.EarlyWindowPoly.white_early_window_actual_sequence
#print axioms Unified.DotTakeover.EarlyWindowPoly.marked_early_window_actual_sequence
#check @Unified.DotTakeover.EarlyWindowPoly.white_early_window_actual_sequence
#check @Unified.DotTakeover.EarlyWindowPoly.marked_early_window_actual_sequence

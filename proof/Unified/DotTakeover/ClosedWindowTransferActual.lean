import Unified.DotTakeover.ClosedWindowTransferCore
import Unified.Local16.StrongSharedKernel

/- Actual-law conditional interface for original regularized-closed-window-transfer-proof.
The only unresolved premise is the one-positive-time marginal projection of
regularization-limit, an original declared dependency. Not a whole acceptance. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.ClosedWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Unified.Local16.Strong.cad_standard
open Strong (Fixed)
open G23.JointLaw (Space Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel law whiteRecord)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Group17.StableArray (fullArray)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

def terminal {E : Type*} [MeasurableSpace E] (v : ℝ≥0) (Q : ProbabilityMeasure (Joint E)) : ProbabilityMeasure State :=
  Q.map (fun z => z.1.val v)

def WhitePowerTerminal (γ : ℝ) (v : ℝ≥0) (μ : State) (Q : ProbabilityMeasure State) : Prop :=
  ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ) (X : Paths.Process S.Ω) (u : Paths.Field S.Ω),
    WhitePath W (.power : SHEClosed.Conditional.Scheme 2) γ μ X u ∧
    Q = S.P.toProbabilityMeasure.map (X v)

def MarkedPowerTerminal (δ : Stable.Index) (γ : ℝ) (v : ℝ≥0) (μ : State) (Q : ProbabilityMeasure State) : Prop :=
  ∃ (S : Space.{0}) (D : Stable.MarkedPRM δ S.P S.ℱ) (X : Paths.Process S.Ω) (u : Paths.Field S.Ω),
    MarkedPath D (.power : SHEClosed.Conditional.Scheme δ.val) γ μ X u ∧
    Q = S.P.toProbabilityMeasure.map (X v)

/-- Exactly the terminal-time projection of regularization-limit, allowing varying starts and original laws. -/
def WhiteTerminalLimit (γ : ℝ) (v : ℝ≥0) : Prop :=
  ∀ (b : ℕ → Fixed 2), Tendsto (fun n => (b n).ξ) atTop (𝓝 0) →
    ∀ (μn : ℕ → State) (μ : State), Tendsto μn atTop (𝓝 μ) →
      ∀ Q : ℕ → ProbabilityMeasure (Joint WhiteData),
        (∀ n, WhiteLaw.{0} (b n).regular γ (μn n) (Q n)) →
        ∃ (φ : ℕ → ℕ) (L : ProbabilityMeasure State), StrictMono φ ∧
          WhitePowerTerminal γ v μ L ∧ Tendsto (fun i => terminal v (Q (φ i))) atTop (𝓝 L)

def MarkedTerminalLimit (δ : Stable.Index) (γ : ℝ) (v : ℝ≥0) : Prop :=
  ∀ (b : ℕ → Fixed δ.val), Tendsto (fun n => (b n).ξ) atTop (𝓝 0) →
    (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (b n).A) →
    ∀ (μn : ℕ → State) (μ : State), Tendsto μn atTop (𝓝 μ) →
      ∀ Q : ℕ → ProbabilityMeasure (Joint MarkedData),
        (∀ n, MarkedLaw.{0} (α:=δ) (b n).regular γ (μn n) (Q n)) →
        ∃ (φ : ℕ → ℕ) (L : ProbabilityMeasure State), StrictMono φ ∧
          MarkedPowerTerminal δ γ v μ L ∧ Tendsto (fun i => terminal v (Q (φ i))) atTop (𝓝 L)

theorem white_closed_window {u k γ : ℝ} (hu : 0 < u) {v : ℝ≥0} (_hv : 0 < v)
    (K : Set (ℝ × State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ → Fixed 2) (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0))
    (limit : WhiteTerminalLimit γ v)
    (Q : ℕ → State → ProbabilityMeasure (Joint WhiteData))
    (hQ : ∀ n μ, WhiteLaw.{0} (b n).regular γ μ (Q n μ))
    (bound : ∀ p ∈ K, ∀ L : ProbabilityMeasure State, WhitePowerTerminal γ v p.2 L →
      chance u k p.1 J L ≤ C) :
    limsup (fun n => ⨆ p ∈ K, chance u k p.1 J (terminal v (Q n p.2))) atTop ≤ C := by
  apply compact_uniform_limsup K hK _ C
  intro n hn z hz a ha hzlim
  obtain ⟨φ,L,hφ,hL,ht⟩ := limit (b ∘ n) (hξ.comp hn.tendsto_atTop)
    (fun i => (z i).2) a.2 ((continuous_snd.tendsto a).comp hzlim) (fun i => Q (n i) (z i).2)
    (fun i => hQ (n i) (z i).2)
  exact ⟨φ,hφ,(moving_closed_limsup hu hJ (((continuous_fst.tendsto a).comp hzlim).comp hφ.tendsto_atTop) ht).trans (bound a ha L hL)⟩

theorem marked_closed_window (δ : Stable.Index) {u k γ : ℝ} (hu : 0 < u) {v : ℝ≥0} (_hv : 0 < v)
    (K : Set (ℝ × State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ → Fixed δ.val) (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0))
    (hA : ∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (b n).A)
    (limit : MarkedTerminalLimit δ γ v)
    (Q : ℕ → State → ProbabilityMeasure (Joint MarkedData))
    (hQ : ∀ n μ, MarkedLaw.{0} (α:=δ) (b n).regular γ μ (Q n μ))
    (bound : ∀ p ∈ K, ∀ L : ProbabilityMeasure State, MarkedPowerTerminal δ γ v p.2 L →
      chance u k p.1 J L ≤ C) :
    limsup (fun n => ⨆ p ∈ K, chance u k p.1 J (terminal v (Q n p.2))) atTop ≤ C := by
  apply compact_uniform_limsup K hK _ C
  intro n hn z hz a ha hzlim
  obtain ⟨φ,L,hφ,hL,ht⟩ := limit (b ∘ n) (hξ.comp hn.tendsto_atTop)
    (fun l r => hn.tendsto_atTop.eventually (hA l r))
    (fun i => (z i).2) a.2 ((continuous_snd.tendsto a).comp hzlim) (fun i => Q (n i) (z i).2)
    (fun i => hQ (n i) (z i).2)
  exact ⟨φ,hφ,(moving_closed_limsup hu hJ (((continuous_fst.tendsto a).comp hzlim).comp hφ.tendsto_atTop) ht).trans (bound a ha L hL)⟩

/-- The law families above can be chosen as the actual B106 strong law kernels,
not merely weak subsequential families. The two original dependencies stay visible. -/
theorem white_closed_window_actual {u k γ : ℝ} (hu : 0 < u) {v : ℝ≥0} (hv : 0 < v)
    (K : Set (ℝ × State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ → Fixed 2) (hγ : RootAux.Admissible 2 γ)
    (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0)) (limit : WhiteTerminalLimit γ v)
    (bound : ∀ p ∈ K, ∀ L : ProbabilityMeasure State, WhitePowerTerminal γ v p.2 L → chance u k p.1 J L ≤ C) :
    ∃ Q : ℕ → State → ProbabilityMeasure (Joint WhiteData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, WhiteLaw.{0} (b n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, WhiteLaw.{0} (b n).regular γ μ R → R = Q n μ) ∧
      limsup (fun n => ⨆ p ∈ K, chance u k p.1 J (terminal v (Q n p.2))) atTop ≤ C := by
  choose Q hQ huQ hgQ hk using fun n => Strong.white_graph_family (b n) hγ
  exact ⟨Q,hk,hQ,huQ,white_closed_window hu hv K hK J hJ C b hξ limit Q hQ bound⟩

theorem marked_closed_window_actual (δ : Stable.Index) {u k γ : ℝ} (hu : 0 < u) {v : ℝ≥0} (hv : 0 < v)
    (K : Set (ℝ × State)) (hK : IsCompact K) (J : Set ℝ) (hJ : IsClosed J)
    (C : ℝ≥0∞) (b : ℕ → Fixed δ.val) (hγ : RootAux.Admissible δ.val γ)
    (hξ : Tendsto (fun n => (b n).ξ) atTop (𝓝 0))
    (hA : ∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (b n).A) (limit : MarkedTerminalLimit δ γ v)
    (bound : ∀ p ∈ K, ∀ L : ProbabilityMeasure State, MarkedPowerTerminal δ γ v p.2 L → chance u k p.1 J L ≤ C) :
    ∃ Q : ℕ → State → ProbabilityMeasure (Joint MarkedData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, MarkedLaw.{0} (α:=δ) (b n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (b n).regular γ μ R → R = Q n μ) ∧
      limsup (fun n => ⨆ p ∈ K, chance u k p.1 J (terminal v (Q n p.2))) atTop ≤ C := by
  choose Q hQ huQ hgQ hk using fun n => Strong.marked_graph_family δ (b n) hγ
  exact ⟨Q,hk,hQ,huQ,marked_closed_window δ hu hv K hK J hJ C b hξ hA limit Q hQ bound⟩

end Unified.DotTakeover.ClosedWindow
#check @Unified.DotTakeover.ClosedWindow.white_closed_window_actual
#print axioms Unified.DotTakeover.ClosedWindow.white_closed_window_actual
#check @Unified.DotTakeover.ClosedWindow.marked_closed_window_actual
#print axioms Unified.DotTakeover.ClosedWindow.marked_closed_window_actual

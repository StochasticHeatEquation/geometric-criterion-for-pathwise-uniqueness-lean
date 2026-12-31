import Unified.DotTakeover.OrdinaryWindowReal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open ClosedWindow (chance terminal WhiteTerminalLimit MarkedTerminalLimit)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

theorem white_ordinary_window_real {γ ρ σ D d A c C : ℝ} (ha : RootAux.Admissible 2 γ)
    (hσ : 0 < σ) (hσρ : σ < ρ) (hβ : 2*σ+SHEClosed.Joint.scaling 2 γ/2 < 1)
    (hD : 0 ≤ D) (hd : 0 < d) (hA : 0 ≤ A) (hc : 0 < c) (hC : c < C)
    (K : Unified.Local17.Physical.Law)
    (bridge : UniformBridge 2 γ (SHEClosed.Joint.scaling 2 γ) D d)
    (restart : PowerRestart 2 γ (SHEClosed.Joint.scaling 2 γ) K)
    (spectral : SpectralBound K (SHEClosed.Joint.scaling 2 γ) ρ A) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0 ≤ M ∧ ∀ bseq : ℕ → Fixed 2,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      (∀ v : ℝ≥0, 0 < v → WhiteTerminalLimit γ v) →
      ∃ Q : ℕ → FM → ProbabilityMeasure (Joint WhiteData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, WhiteLaw.{0} (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, WhiteLaw.{0} (bseq n).regular γ μ R → R = Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0 < s → s ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ := by
  intro k
  obtain ⟨M,hM,h⟩ := white_ordinary_window ha hσ hσρ hβ hD hd hA hc hC K bridge restart spectral
  refine ⟨M,hM,?_⟩
  intro bseq hξ limit
  obtain ⟨Q,hkQ,hQ,huQ,win⟩ := h bseq hξ limit
  refine ⟨Q,hkQ,hQ,huQ,?_⟩
  intro s v hs hsv hv
  exact real_limsup_transfer hs k c C (fun n μ => terminal v (Q n μ)) (by positivity) (win s v hs hsv hv)

theorem marked_ordinary_window_real (δ : Stable.Index) {γ ρ σ D d A c C : ℝ} (ha : RootAux.Admissible δ.val γ)
    (hσ : 0 < σ) (hσρ : σ < ρ) (hβ : 2*σ+SHEClosed.Joint.scaling δ.val γ/2 < 1)
    (hD : 0 ≤ D) (hd : 0 < d) (hA : 0 ≤ A) (hc : 0 < c) (hC : c < C)
    (K : Unified.Local17.Physical.Law)
    (bridge : UniformBridge δ.val γ (SHEClosed.Joint.scaling δ.val γ) D d)
    (restart : PowerRestart δ.val γ (SHEClosed.Joint.scaling δ.val γ) K)
    (spectral : SpectralBound K (SHEClosed.Joint.scaling δ.val γ) ρ A) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0 ≤ M ∧ ∀ bseq : ℕ → Fixed δ.val,
      Tendsto (fun n => (bseq n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (bseq n).A) →
      (∀ v : ℝ≥0, 0 < v → MarkedTerminalLimit δ γ v) →
      ∃ Q : ℕ → FM → ProbabilityMeasure (Joint MarkedData),
      (∀ n, IsKernel (Q n)) ∧ (∀ n μ, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ (Q n μ)) ∧
      (∀ n μ R, MarkedLaw.{0} (α:=δ) (bseq n).regular γ μ R → R = Q n μ) ∧
      ∀ (s : ℝ) (v : ℝ≥0), 0 < s → s ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
        limsup (fun n => ⨆ μ : FM, ordinaryRealAverage s k c C (terminal v (Q n μ))) atTop ≤
          M*(s/((v:ℝ)+s))^σ := by
  intro k
  obtain ⟨M,hM,h⟩ := marked_ordinary_window δ ha hσ hσρ hβ hD hd hA hc hC K bridge restart spectral
  refine ⟨M,hM,?_⟩
  intro bseq hξ hInt limit
  obtain ⟨Q,hkQ,hQ,huQ,win⟩ := h bseq hξ hInt limit
  refine ⟨Q,hkQ,hQ,huQ,?_⟩
  intro s v hs hsv hv
  exact real_limsup_transfer hs k c C (fun n μ => terminal v (Q n μ)) (by positivity) (win s v hs hsv hv)

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_window_real
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_window_real
#check @Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_window_real
#check @Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_window_real

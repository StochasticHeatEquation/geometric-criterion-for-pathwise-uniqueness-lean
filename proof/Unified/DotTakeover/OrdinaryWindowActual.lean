import Unified.DotTakeover.OrdinaryWindowAssemble
import Unified.DotTakeover.OrdinaryWindowLawHelpers

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowActual
open TruncatedSpectral OrdinaryWindowPower OrdinaryWindowLR
open ClosedWindow (chance terminal chance_physical WhitePowerTerminal MarkedPowerTerminal WhiteTerminalLimit MarkedTerminalLimit)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc
/-- Exact original ordinary-window estimate for the actual strong regularized
Gaussian law kernels, uniform in all finite nonnegative initial measures.
The three unresolved interfaces are original bridge descent, power restart /
spectral semigroup, and regularization-limit, not a uniform-window assumption. -/
theorem white_ordinary_window {γ ρ σ D d A c C : ℝ} (ha : RootAux.Admissible 2 γ)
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
        limsup (fun n => ⨆ μ : FM, ordinaryAverage
          (fun x => chance s k x (Icc c C) (terminal v (Q n μ)))) atTop ≤
          ENNReal.ofReal (M*(s/((v:ℝ)+s))^σ) := by
  intro k
  have hk : 0 ≤ k := scalingPositive ha.lower ha.upper ha.sub
  obtain ⟨τ,hστ,hτρ,hβp,hβτ⟩ := choose_sigma hk hσ hσρ hβ
  have hτ := hσ.trans hστ
  have hCp := hc.trans hC
  obtain ⟨A0,hA0,highBound⟩ := high_mean_bound (k:=k) (γ:=γ) (c:=c)
    hD hd ha.sub hk hCp
  obtain ⟨K0,hK0,powerBound⟩ := truncated_power_window ha hA hD hd
    (show 0 < c/2 by positivity) (show c/2 ≤ C by linarith) hτ hτρ.le
  let E := (8/c)*Real.exp (1/2)
  obtain ⟨M,hM,assemble⟩ := ordinary_assembly hk hσ hστ hβτ hK0 hA0
    (show 0 ≤ E by dsimp [E]; positivity)
  refine ⟨M,hM,?_⟩
  intro bseq hξ limit
  choose Q hQ huQ hgQ hkQ using fun n => Strong.white_graph_family (bseq n) ha
  refine ⟨Q,hkQ,hQ,huQ,?_⟩
  intro s v hs hsv hv
  let H := (v:ℝ)+s
  let r := s/H
  let B := H^k/r
  let L := cutoffLog k r
  let β := 2*τ+k/2
  let p := fun n μ x => chance s k x (Icc c C) (terminal v (Q n μ))
  let q := fun n μ x => chance s k x (Icc (c/2) C) (terminal v (Q n μ))
  have hH : 0 < H := by dsimp [H]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/2 := by dsimp [r]; apply (div_le_iff₀ hH).mpr; dsimp [H]; linarith
  have hL : 1 ≤ L := cutoff_one hk hr hr1
  have hvp : 0 < v := NNReal.coe_pos.mp (hs.trans_le hsv)
  have hRv : (H-s).toNNReal = v := by dsimp [H]; rw [add_sub_cancel_right,Real.toNNReal_coe]
  apply assemble s v hs hsv hv p q
  · intro n μ x; exact chance_le_one _ _ _ _ _
  · intro n μ x hx hhi
    obtain ⟨S,hcap,W,X,u,sol⟩ := Strong.white_source (bseq n) ha μ
    have hh := highBound S.P X μ (bridge S.P (dr:=.white W) sol) s v x hs hr1
      (normalized_high hH μ hhi)
    change p n μ x ≤ _
    dsimp [p]
    rw [ClosedWindow.white_any_ambient ha (huQ n) sol v, chance_physical hs isClosed_Icc sol.data.adapted]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hh
  · intro n μ x R hR hl hr'
    exact white_order_cut (bseq n) ha (huQ n) μ v hs hc hR x hl hr'
  · intro R hR m
    have hLR : 1 ≤ L*R := one_le_mul_of_one_le_of_one_le hL hR
    refine ClosedWindow.white_closed_window hs hvp _ (relative_compact _ _) _ isClosed_Icc _
      bseq hξ (limit v hvp) Q hQ ?_
    intro z hz Qp hQp
    obtain ⟨S,W,X,u,sol,rfl⟩ := hQp
    have rest := restart_weight_from_spectral (d:=.white W) sol
      (restart S.P (dr:=.white W) sol) spectral
    have hh := powerBound S.P (dr:=.white W) sol (bridge S.P (dr:=.white W) sol)
      rest H (L*R) s z.1 hs (by dsimp [H]; linarith [v.coe_nonneg]) hLR (relative_support m hz)
    rw [hRv] at hh
    rw [chance_physical hs isClosed_Icc sol.data.adapted]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hh

/-- Exact original ordinary-window estimate for the actual strong regularized
Gaussian law kernels, uniform in all finite nonnegative initial measures.
The three unresolved interfaces are original bridge descent, power restart /
spectral semigroup, and regularization-limit, not a uniform-window assumption. -/
theorem marked_ordinary_window (δ : Stable.Index) {γ ρ σ D d A c C : ℝ} (ha : RootAux.Admissible δ.val γ)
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
        limsup (fun n => ⨆ μ : FM, ordinaryAverage
          (fun x => chance s k x (Icc c C) (terminal v (Q n μ)))) atTop ≤
          ENNReal.ofReal (M*(s/((v:ℝ)+s))^σ) := by
  intro k
  have hk : 0 ≤ k := scalingPositive ha.lower ha.upper ha.sub
  obtain ⟨τ,hστ,hτρ,hβp,hβτ⟩ := choose_sigma hk hσ hσρ hβ
  have hτ := hσ.trans hστ
  have hCp := hc.trans hC
  obtain ⟨A0,hA0,highBound⟩ := high_mean_bound (k:=k) (γ:=γ) (c:=c)
    hD hd ha.sub hk hCp
  obtain ⟨K0,hK0,powerBound⟩ := truncated_power_window ha hA hD hd
    (show 0 < c/2 by positivity) (show c/2 ≤ C by linarith) hτ hτρ.le
  let E := (8/c)*Real.exp (1/2)
  obtain ⟨M,hM,assemble⟩ := ordinary_assembly hk hσ hστ hβτ hK0 hA0
    (show 0 ≤ E by dsimp [E]; positivity)
  refine ⟨M,hM,?_⟩
  intro bseq hξ hInt limit
  choose Q hQ huQ hgQ hkQ using fun n => Strong.marked_graph_family δ (bseq n) ha
  refine ⟨Q,hkQ,hQ,huQ,?_⟩
  intro s v hs hsv hv
  let H := (v:ℝ)+s
  let r := s/H
  let B := H^k/r
  let L := cutoffLog k r
  let β := 2*τ+k/2
  let p := fun n μ x => chance s k x (Icc c C) (terminal v (Q n μ))
  let q := fun n μ x => chance s k x (Icc (c/2) C) (terminal v (Q n μ))
  have hH : 0 < H := by dsimp [H]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/2 := by dsimp [r]; apply (div_le_iff₀ hH).mpr; dsimp [H]; linarith
  have hL : 1 ≤ L := cutoff_one hk hr hr1
  have hvp : 0 < v := NNReal.coe_pos.mp (hs.trans_le hsv)
  have hRv : (H-s).toNNReal = v := by dsimp [H]; rw [add_sub_cancel_right,Real.toNNReal_coe]
  apply assemble s v hs hsv hv p q
  · intro n μ x; exact chance_le_one _ _ _ _ _
  · intro n μ x hx hhi
    obtain ⟨S,hcap,J,X,u,sol⟩ := Strong.marked_source δ (bseq n) ha μ
    have hh := highBound S.P X μ (bridge S.P (dr:=.marked J) sol) s v x hs hr1
      (normalized_high hH μ hhi)
    change p n μ x ≤ _
    dsimp [p]
    rw [ClosedWindow.marked_any_ambient ha (huQ n) sol v, chance_physical hs isClosed_Icc sol.data.adapted]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hh
  · intro n μ x R hR hl hr'
    exact marked_order_cut δ (bseq n) ha (huQ n) μ v hs hc hR x hl hr'
  · intro R hR m
    have hLR : 1 ≤ L*R := one_le_mul_of_one_le_of_one_le hL hR
    refine ClosedWindow.marked_closed_window δ hs hvp _ (relative_compact _ _) _ isClosed_Icc _
      bseq hξ hInt (limit v hvp) Q hQ ?_
    intro z hz Qp hQp
    obtain ⟨S,J,X,u,sol,rfl⟩ := hQp
    have rest := restart_weight_from_spectral (d:=.marked J) sol
      (restart S.P (dr:=.marked J) sol) spectral
    have hh := powerBound S.P (dr:=.marked J) sol (bridge S.P (dr:=.marked J) sol)
      rest H (L*R) s z.1 hs (by dsimp [H]; linarith [v.coe_nonneg]) hLR (relative_support m hz)
    rw [hRv] at hh
    rw [chance_physical hs isClosed_Icc sol.data.adapted]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hh

end Unified.DotTakeover.OrdinaryWindowActual
#print axioms Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_window
#print axioms Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_window
#check @Unified.DotTakeover.OrdinaryWindowActual.white_ordinary_window
#check @Unified.DotTakeover.OrdinaryWindowActual.marked_ordinary_window

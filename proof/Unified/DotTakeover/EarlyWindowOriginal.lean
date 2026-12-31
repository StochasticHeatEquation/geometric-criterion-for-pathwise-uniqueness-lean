import Unified.DotTakeover.EarlyWindowFromSpectral
import Unified.DotTakeover.EarlyWindowIntegratedEvent

/-! Literal early-window conclusion on the manuscript grids. The stronger
free-scale bound and its alternative radius interface are separate theorems. -/
noncomputable section
universe uΩ
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow.ActualPair
open SHEUnified.G20Exact.Entropy (Time H terminal)
open G23.JointLaw (path path_meas path_agrees Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage canonicalPowerKernel)
open Unified.Local16.Bias
attribute [local instance] EarlyWindowPoly.SampleLaw.m EarlyWindowPoly.SampleLaw.pProb EarlyWindowPoly.SampleLaw.qProb SHEUnified.R2B.weak_borel
  SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1400000

theorem mesh_allowed {D0 : ℝ} {i : ℕ} (hD : 1 ≤ D0) (hi : 2 ≤ i) :
    let h := ((2:ℝ)^i)⁻¹
    let u := h / D0
    0 < u ∧ u ≤ h ∧ h ≤ 1/4 := by
  intro h u
  have hp : 0 < h := by unfold h; positivity
  have hD' : 0 < D0 := zero_lt_one.trans_le hD
  refine ⟨div_pos hp hD', div_le_self hp.le hD, ?_⟩
  have hpw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 2^2) hpw).trans (by norm_num)

/-- Gaussian case from the original Q_b V ≤ A b^ρ V clause
of the spectral proposition, with V read on the actual power kernel. -/
theorem white_early_window_original {γ σ ρ A H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible 2 γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling 2 γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hA : 0 ≤ A)
    (spectral : ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling 2 γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν) :
    let k := SHEClosed.Joint.scaling 2 γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type uΩ} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {μ ν : ℕ → FM} {B : ℕ → Strong.Fixed 2} {d K : ℕ → ℝ}
      {W : ∀ n, WhiteNoise (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (μ n) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, (Y n t ω : Measure ℝ) ≤ (X n t ω : Measure ℝ)) →
      (∀ n, 0 < d n) → (∀ n, ((μ n).mass : ℝ) - ((ν n).mass : ℝ) = d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ D0 : ℝ, 1 ≤ D0 → ∀ i : ℕ, 2 ≤ i →
      let h := ((2:ℝ)^i)⁻¹
      let u := h / D0
      ∀ᶠ n in atTop,
        let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
        let E := fun t x : ℝ => {ω |
          HeatStart.evolve (Y n (t-h+u).toNNReal ω) (H0*u) x ≤ C0*u^k ∧
          c0*u^(k+1/2) ≤ (Y n (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
        (∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
          ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂Q) ≤ M*(1+G)*u^σ + e n := by
  intro k
  obtain ⟨M,hM,bound⟩ := white_early_window_spectral ha hσ hσρ hρ hβ hH0 hc0 hC0 hA spectral
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w μ ν B d K W hξ hX hY ho hd he hk G hg hG
  obtain ⟨e,he₀,helim,rate⟩ := bound hξ hX hY ho hd he hk G hg hG
  refine ⟨e,he₀,helim,?_⟩
  intro D0 hD i hi h u
  obtain ⟨hu,huh,hh⟩ := mesh_allowed hD hi
  filter_upwards [rate h u hu huh hh] with n hn
  exact (eventBracket_original (h:=h) (k:=k) (c0:=c0) (C0:=C0)
    (hX n) (hY n) (ho n) (hd n) (he n) hu hH0).2.2.ge.trans hn

/-- Marked stable case from the original Q_b V ≤ A b^ρ V clause
of the spectral proposition, with V read on the actual power kernel. -/
theorem marked_early_window_original (δ : Stable.Index) {γ σ ρ A H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling δ.val γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hA : 0 ≤ A)
    (spectral : ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling δ.val γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν) :
    let k := SHEClosed.Joint.scaling δ.val γ
    ∃ M : ℝ, 0 ≤ M ∧
    ∀ {Ω : ℕ → Type uΩ} [m : ∀ n, MeasurableSpace (Ω n)]
      {P : ∀ n, Measure (Ω n)} {F : ∀ n, Filtration ℝ≥0 (m n)}
      [∀ n, IsProbabilityMeasure (P n)] [∀ n, (F n).IsComplete (P n)]
      [∀ n, (F n).IsRightContinuous]
      {X Y : ∀ n, Paths.Process (Ω n)} {v w : ∀ n, Paths.Field (Ω n)}
      {μ ν : ℕ → FM} {B : ℕ → Strong.Fixed δ.val} {d K : ℕ → ℝ}
      {D : ∀ n, Stable.MarkedPRM δ (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (B n).A) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (μ n) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, ∀ᵐ ω ∂P n, ∀ t, (Y n t ω : Measure ℝ) ≤ (X n t ω : Measure ℝ)) →
      (∀ n, 0 < d n) → (∀ n, ((μ n).mass : ℝ) - ((ν n).mass : ℝ) = d n) →
      Tendsto K atTop atTop →
      ∀ G : ℝ, 0 < G →
      (∀ n, (∫ ω, min (K n) (Real.log (ratio (X n) (Y n) (d n) 2 ω))
        ∂Bias.law (P n) (ratio (X n) (Y n) (d n)) 2) < G) →
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ D0 : ℝ, 1 ≤ D0 → ∀ i : ℕ, 2 ≤ i →
      let h := ((2:ℝ)^i)⁻¹
      let u := h / D0
      ∀ᶠ n in atTop,
        let Q := Bias.law (P n) (ratio (X n) (Y n) (d n)) 2
        let E := fun t x : ℝ => {ω |
          HeatStart.evolve (Y n (t-h+u).toNNReal ω) (H0*u) x ≤ C0*u^k ∧
          c0*u^(k+1/2) ≤ (Y n (t-h+u).toNNReal ω).toMeasure.real (Metric.ball x (Real.sqrt u))}
        (∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
          ∫ ω, (E t x).indicator (fun _ => (1:ℝ)) ω ∂Q) ≤ M*(1+G)*u^σ + e n := by
  intro k
  obtain ⟨M,hM,bound⟩ := marked_early_window_spectral δ ha hσ hσρ hρ hβ hH0 hc0 hC0 hA spectral
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w μ ν B d K D hξ hInt hX hY ho hd he hk G hg hG
  obtain ⟨e,he₀,helim,rate⟩ := bound hξ hInt hX hY ho hd he hk G hg hG
  refine ⟨e,he₀,helim,?_⟩
  intro D0 hD i hi h u
  obtain ⟨hu,huh,hh⟩ := mesh_allowed hD hi
  filter_upwards [rate h u hu huh hh] with n hn
  exact (eventBracket_original (h:=h) (k:=k) (c0:=c0) (C0:=C0)
    (hX n) (hY n) (ho n) (hd n) (he n) hu hH0).2.2.ge.trans hn

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.white_early_window_original
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.marked_early_window_original

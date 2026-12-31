import Unified.DotTakeover.EarlyWindowKernelUniform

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

/-- Gaussian case, using only the uniform deterministic-start ordinary
window for the same B106 laws. The stopping time and the conditional
restart are constructed. The bound holds for every fixed 0 < u ≤ h ≤ 1/4. -/
theorem white_early_window_ordinary {γ σ H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible 2 γ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (ordinary :
      let k := SHEClosed.Joint.scaling 2 γ
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0) (c+1)
      ∃ L : ℝ, 0 ≤ L ∧ ∀ B : ℕ → Strong.Fixed 2,
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      ∃ Q : ℕ → FM → ProbabilityMeasure (Joint WhiteData),
        (∀ n, IsKernel (Q n)) ∧
        (∀ n μ, WhiteLaw.{0} (B n).regular γ μ (Q n μ)) ∧
        (∀ n μ R, WhiteLaw.{0} (B n).regular γ μ R → R = Q n μ) ∧
        ∀ (s : ℝ) (v : ℝ≥0), 0 < s → s ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
          limsup (fun n => ⨆ μ : FM,
            ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
              L*(s/((v:ℝ)+s))^σ) :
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
      ∀ h u : ℝ, 0 < u → u ≤ h → h ≤ 1/4 →
      ∀ᶠ n in atTop, eventBracket (P n) (X n) (Y n) (d n) h u k H0 c0 C0 ≤
        M*(1+G)*u^σ + e n := by
  intro k
  obtain ⟨L,hL,ord⟩ := ordinary
  obtain ⟨M,hM,estimate⟩ := kernel_uniform (E:=WhiteData) ha.lower hσ hσ1 hL
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w μ ν B d K W hξ hX hY ho hd he hk G hg hG
  obtain ⟨Q,hQ,_,uniq,window⟩ := ord B hξ
  have build (n : ℕ) := stopped_pair (hX n) (hY n) (ho n) (hd n) (he n) hg (hG n)
  choose S entropy tv actual brackets using build
  refine ⟨fun n => DotBias6.remainder G (K n), fun _ => remainder_nonneg hg _,
    DotBias6.remainder_tendsto hk G, ?_⟩
  intro h u hu huh hh
  have bound := estimate G hg h u k H0 c0 C0 hu huh hh hH0 hc0 hC0 S Q K entropy tv hQ
    (fun r => window u r hu)
  have applied : ∀ᶠ n in atTop, EarlyWindowPoly.sampledBracket (S n) h u k H0 c0 C0 ≤
      M*(1+G)*u^σ + DotBias6.remainder G (K n) := by
    apply bound
    intro n N _ _
    have act : EarlyWindowPoly.WhiteSampleActual (S n) (B n) γ := actual n
    obtain ⟨F',fc,fr,W',Y',w',ν',sol,hF,hY'⟩ := act
    let _ := fc
    let _ := fr
    rw [hF]
    exact restart_read_congr_version hY'
      (white_restart_reads (B n) ha sol (Q n) (uniq n) hu huh hh N)
  filter_upwards [applied] with n hn
  rw [← brackets n h u k H0 c0 C0 hu huh hh]
  exact hn

/-- Marked stable case, using only the uniform deterministic-start ordinary
window for the same B106 laws. The stopping time and the conditional
restart are constructed. The bound holds for every fixed 0 < u ≤ h ≤ 1/4. -/
theorem marked_early_window_ordinary (δ : Stable.Index) {γ σ H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (ordinary :
      let k := SHEClosed.Joint.scaling δ.val γ
      let c := c0*heatKernel 1 1
      let C := max (Real.sqrt H0*C0) (c+1)
      ∃ L : ℝ, 0 ≤ L ∧ ∀ B : ℕ → Strong.Fixed δ.val,
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (B n).A) →
      ∃ Q : ℕ → FM → ProbabilityMeasure (Joint MarkedData),
        (∀ n, IsKernel (Q n)) ∧
        (∀ n μ, MarkedLaw.{0} (α:=δ) (B n).regular γ μ (Q n μ)) ∧
        (∀ n μ R, MarkedLaw.{0} (α:=δ) (B n).regular γ μ R → R = Q n μ) ∧
        ∀ (s : ℝ) (v : ℝ≥0), 0 < s → s ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
          limsup (fun n => ⨆ μ : FM,
            ordinaryRealAverage s k c C (ClosedWindow.terminal v (Q n μ))) atTop ≤
              L*(s/((v:ℝ)+s))^σ) :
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
      ∀ h u : ℝ, 0 < u → u ≤ h → h ≤ 1/4 →
      ∀ᶠ n in atTop, eventBracket (P n) (X n) (Y n) (d n) h u k H0 c0 C0 ≤
        M*(1+G)*u^σ + e n := by
  intro k
  obtain ⟨L,hL,ord⟩ := ordinary
  obtain ⟨M,hM,estimate⟩ := kernel_uniform (E:=MarkedData) ha.lower hσ hσ1 hL
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w μ ν B d K D hξ hInt hX hY ho hd he hk G hg hG
  obtain ⟨Q,hQ,_,uniq,window⟩ := ord B hξ hInt
  have build (n : ℕ) := stopped_pair (hX n) (hY n) (ho n) (hd n) (he n) hg (hG n)
  choose S entropy tv actual brackets using build
  refine ⟨fun n => DotBias6.remainder G (K n), fun _ => remainder_nonneg hg _,
    DotBias6.remainder_tendsto hk G, ?_⟩
  intro h u hu huh hh
  have bound := estimate G hg h u k H0 c0 C0 hu huh hh hH0 hc0 hC0 S Q K entropy tv hQ
    (fun r => window u r hu)
  have applied : ∀ᶠ n in atTop, EarlyWindowPoly.sampledBracket (S n) h u k H0 c0 C0 ≤
      M*(1+G)*u^σ + DotBias6.remainder G (K n) := by
    apply bound
    intro n N _ _
    have act : EarlyWindowPoly.MarkedSampleActual δ (S n) (B n) γ := actual n
    obtain ⟨F',fc,fr,D',Y',w',ν',sol,hF,hY'⟩ := act
    let _ := fc
    let _ := fr
    rw [hF]
    exact restart_read_congr_version hY'
      (marked_restart_reads δ (B n) ha sol (Q n) (uniq n) hu huh hh N)
  filter_upwards [applied] with n hn
  rw [← brackets n h u k H0 c0 C0 hu huh hh]
  exact hn

end Unified.DotTakeover.EarlyWindow.ActualPair
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.white_early_window_ordinary
#print axioms Unified.DotTakeover.EarlyWindow.ActualPair.marked_early_window_ordinary

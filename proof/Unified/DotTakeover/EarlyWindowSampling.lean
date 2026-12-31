import Unified.Local16.StrongOrderActual
import Unified.DotTakeover.EarlyWindowOriginal

/-! Early windows at the actual sampling starts λ and λ + dπ₀. -/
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

variable {d : ℝ}

/-- The deterministic upper starting measure in the sampling convention. -/
def upper (ν : FiniteMeasure ℝ) (d : ℝ) (π₀ : ProbabilityMeasure ℝ) : FiniteMeasure ℝ :=
  ν + d.toNNReal • π₀.toFiniteMeasure

theorem upper_order (ν : FiniteMeasure ℝ) (d : ℝ) (π₀ : ProbabilityMeasure ℝ) :
    ν.toMeasure ≤ (upper ν d π₀).toMeasure := by
  rw [upper,FiniteMeasure.toMeasure_add]
  exact Measure.le_add_right le_rfl

theorem upper_mass (ν : FiniteMeasure ℝ) (hd : 0 < d) (π₀ : ProbabilityMeasure ℝ) :
    ((upper ν d π₀).mass : ℝ) - ν.mass = d := by
  have e : (upper ν d π₀).mass = ν.mass + d.toNNReal := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass,upper,FiniteMeasure.toMeasure_add,add_apply,
      FiniteMeasure.toMeasure_smul,smul_apply,← FiniteMeasure.ennreal_mass,
      ← FiniteMeasure.ennreal_mass,ProbabilityMeasure.mass_toFiniteMeasure,ENNReal.coe_add]
    simp
  rw [e,NNReal.coe_add,Real.coe_toNNReal _ hd.le,add_sub_cancel_left]

/-- A finite upper bound in the spectral proposition may be increased to a
nonnegative one because the two heat moments in V are nonnegative. -/
theorem nonnegative_spectral_bound {α γ ρ : ℝ} {ha : RootAux.Admissible α γ}
    (h : ∃ A : ℝ, ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling α γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
      Unified.Local17.readQ (canonicalPowerKernel ha) Unified.Local17.Physical.focus
        (SHEClosed.Joint.scaling α γ) q Unified.Local17.Physical.wide ν ≤
          A*q^ρ*Unified.Local17.Physical.wide ν := by
  obtain ⟨A,hA⟩ := h
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro q hq ν
  have hm (s : ℝ) : 0 ≤ Unified.Local17.Physical.moment ν s :=
    integral_nonneg fun _ => heatKernel_nonneg _ _
  have hw : 0 ≤ Unified.Local17.Physical.wide ν := by
    unfold Unified.Local17.Physical.wide
    have h1 := hm 1
    have h128 := hm 128
    positivity
  exact (hA q hq ν).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq.1.le ρ)) hw)

/-- The spectral upper bound is the clause of Proposition spectral for the power kernel. -/
theorem white_early_window_sampling {γ σ ρ H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible 2 γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling 2 γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (spectral : ∃ A : ℝ, ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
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
      {ν : ℕ → FM} {π₀ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → Strong.Fixed 2} {d K : ℕ → ℝ}
      {W : ∀ n, WhiteNoise (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.white (W n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, 0 < d n) →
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
  obtain ⟨A,hA,hpow⟩ := nonnegative_spectral_bound (ha:=ha) spectral
  obtain ⟨M,hM,bound⟩ := white_early_window_original.{uΩ} ha hσ hσρ hρ hβ hH0 hc0 hC0 hA hpow
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w ν π₀ B d K W hξ hX hY hd hk G hg hG
  have ho (n : ℕ) := Strong.pathwise_order (b:=B n) (hY n) (hX n)
    (upper_order (ν n) (d n) (π₀ n))
  exact bound (B:=B) (W:=W) (X:=X) (Y:=Y) (v:=v) (w:=w)
    (μ:=fun n => upper (ν n) (d n) (π₀ n)) (ν:=ν) (d:=d) (K:=K)
    hξ hX hY ho hd (fun n => upper_mass (ν n) (hd n) (π₀ n)) hk G hg hG

/-- The spectral upper bound is the clause of Proposition spectral for the power kernel. -/
theorem marked_early_window_sampling (δ : Stable.Index) {γ σ ρ H0 c0 C0 : ℝ}
    (ha : RootAux.Admissible δ.val γ) (hσ : 0 < σ) (hσρ : σ < ρ) (hρ : ρ < 1/2)
    (hβ : 2*σ + SHEClosed.Joint.scaling δ.val γ/2 < 1)
    (hH0 : 1 ≤ H0) (hc0 : 0 < c0) (hC0 : 0 < C0)
    (spectral : ∃ A : ℝ, ∀ q ∈ Ioc (0:ℝ) 1, ∀ ν : FM,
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
      {ν : ℕ → FM} {π₀ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → Strong.Fixed δ.val} {d K : ℕ → ℝ}
      {D : ∀ n, Stable.MarkedPRM δ (P n) (F n)},
      Tendsto (fun n => (B n).ξ) atTop (𝓝 0) →
      (∀ l r : ℝ, ∀ᶠ n in atTop, Icc l r ⊆ (B n).A) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (upper (ν n) (d n) (π₀ n)) (X n) (v n)) →
      (∀ n, SchemePath (ClockRoot.Driver.marked (D n)) (B n).scheme γ (ν n) (Y n) (w n)) →
      (∀ n, 0 < d n) →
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
  obtain ⟨A,hA,hpow⟩ := nonnegative_spectral_bound (ha:=ha) spectral
  obtain ⟨M,hM,bound⟩ := marked_early_window_original.{uΩ} δ ha hσ hσρ hρ hβ hH0 hc0 hC0 hA hpow
  refine ⟨M,hM,?_⟩
  intro Ω m P F pP hFc hFr X Y v w ν π₀ B d K D hξ hInt hX hY hd hk G hg hG
  have ho (n : ℕ) := Strong.pathwise_order (b:=B n) (hY n) (hX n)
    (upper_order (ν n) (d n) (π₀ n))
  exact bound (B:=B) (D:=D) (X:=X) (Y:=Y) (v:=v) (w:=w)
    (μ:=fun n => upper (ν n) (d n) (π₀ n)) (ν:=ν) (d:=d) (K:=K)
    hξ hInt hX hY ho hd (fun n => upper_mass (ν n) (hd n) (π₀ n)) hk G hg hG

end Unified.DotTakeover.EarlyWindow.ActualPair

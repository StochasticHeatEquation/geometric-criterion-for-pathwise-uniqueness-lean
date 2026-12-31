import EWhiteProjection

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
open Unified.Mild Unified.LinearInputs16 SHEClosed.Joint
open SHEClosed.Conditional SHEUnified.Group19
open scoped BoundedContinuousFunction CompactlySupported RealInnerProductSpace

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {W : WhiteNoise P F}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible 2 γ}

/-- Deterministic heat projection requested from D. The last assertion is a
statement on two L² representatives on a strip, with no stochastic objects. -/
def WhiteHeatTest (ν : FiniteMeasure ℝ) : Prop :=
  ∀ f : C_c(ℝ,ℝ), ∀ hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f,
    ∀ q : ℚ, 0 < (q : ℝ) → ∃ (T : ℕ) (x : Conv.Space),
      (q : ℝ) ≤ T ∧
      (∀ s ∈ Ioc (0:ℝ≥0) T, ∀ y, ⟪x,Conv.atom T s y⟫ = max ((q:ℝ)-s) 0 * f y) ∧
      ⟪x,Conv.init T ν⟫ = (q:ℝ) * (∫ y, f y ∂ν) ∧
      ∀ (e : Space) (Y : Conv.Space), value (read e) =ᵐ[Clock.spaceTime T] ⇑Y →
        (∫ t in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
          (pairing read (SHEClosed.Actual.second f hf)) e t) = ⟪x,Y⟫

theorem MildAt.white_ramp (mild : MildAt (.white W) h k T ν u v N)
    (g : Gaussian.Multiplier W 1 (amp h k u v))
    {q : ℚ} (hq : 0 < (q:ℝ)) (ht : (q:ℝ) ≤ T) {x : Conv.Space} {f : ℝ →ᵇ ℝ}
    (ha : ∀ s ∈ Ioc (0:ℝ≥0) T, ∀ y, ⟪x,Conv.atom T s y⟫ = max ((q:ℝ)-s) 0 * f y) :
    ∀ᵐ ω ∂P, ⟪x,N T ω⟫ = rampAt g.noise f q ω := by
  have ht' : Real.toNNReal q ≤ (T:ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr ht
  apply white_ramp_projection ht' _ g mild.stochastic
  simpa only [Real.coe_toNNReal _ hq.le] using ha

variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]
    {φ : ℕ → ℕ} {B : WhiteNoise P F}
    {A' B' : WhiteNoise (prob Q) (history Q F)}

theorem WhiteLimit.stage_projection (l : WhiteLimit W B γ μ Z u V Q φ A' B')
    (i : ℕ) (mild : MildAt (.white B) h (φ i + 1) T ν u (V (φ i)) N)
    {q : ℚ} (hq : 0 < (q:ℝ)) (ht : (q:ℝ) ≤ T) {x : Conv.Space} {f : ℝ →ᵇ ℝ}
    (ha : ∀ s ∈ Ioc (0:ℝ≥0) T, ∀ y, ⟪x,Conv.atom T s y⟫ = max ((q:ℝ)-s) 0 * f y) :
    ∀ᵐ ω ∂P, ⟪x,N T ω⟫ = rampAt (stageWhite l.obs (admissible h) B i) f q ω := by
  exact mild.white_ramp ⟨(constants h).stage_inputs (l.obs.before i) (increasing φ i)⟩ hq ht ha

theorem WhiteLimit.rational_residual (l : WhiteLimit W B γ μ Z u V Q φ A' B')
    (a : Approx (.white B) h ν u V) (d : WhiteHeatTest ν) :
    RationalResidual P ν (fun i => path (V (φ i)))
      (fun i f => rampAt (stageWhite l.obs (admissible h) B i) f) := by
  intro f hf q hq i
  obtain ⟨T,x,ht,ha,hi,hd⟩ := d f hf q hq
  obtain ⟨M,hm⟩ := (a (φ i)).solves T
  have hr := (a (φ i)).represented (l.obs.before i).pu (by positivity)
  have hp := l.stage_projection i hm hq ht (x := x) (f := f.toBoundedContinuousFunction) ha
  filter_upwards [hp,hm.mild,represent_box coords hr (a (φ i)).predictable T] with ω he hw hω
  have eq : value (read (path (V (φ i)) ω)) =ᵐ[Clock.spaceTime T] ⇑(U T ν M ω) := by
    filter_upwards [hω,hw] with z hz hz'
    exact (congrArg (fun u : ℝ≥0 => (u:ℝ)) hz).trans hz'
  rw [hd _ _ eq,U,inner_add_right,hi,he]

#print axioms MildAt.white_ramp
#print axioms WhiteLimit.stage_projection
#print axioms WhiteLimit.rational_residual
end SHEUnified.TriHeat

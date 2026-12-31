import Unified.Hit27.HitSignal27

/- The terminal test 1 is read separately from the compactly supported
   tests used in weak recovery. All statements are at deterministic times. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1400000
open scoped CompactlySupported
open Unified.Mild (Test Good weak_current_pair)
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (LocalField Averaged Tests second flat flat_good realized_tests
    realized_white stable_limit_ramps gaussian_recovery stable_recovery rampAt ramp_agrees
    ramp_good horizon_ibp residual_int residual_cont)
open SHEClosed.Actual.Limit
open SHEClosed.Actual.PathSpace (coords limit_rep)

open Unified.Mild (backward backward_good)
variable {γ : ℝ} {μ : State}

theorem white_at {b : Scheme 2} {q : Run.{u} WhiteData}
    (ha : Admissible 2 γ) (hv : GoodField q) {W : WhiteNoise q.S.P q.S.ℱ}
    (hA : q.A = whiteRecord W) (w : Gaussian.Multiplier W 1 (amplitude b γ q.u)) :
    SignalAt b γ whiteTiles whiteModulus q w.noise := by
  have hr := limit_rep hv.1 hv.2
  have hrec : WhiteRecord W address (whiteTiles ∘ q.A) := by rw [hA]; exact white_recorded W
  refine ⟨hv,SHEClosed.Actual.white_tests w,?_⟩
  intro N g hg
  refine ⟨(w.noise_adapted hg N).mono (q.S.ℱ.le _) le_rfl,?_⟩
  intro ε he η d h1 ht
  exact switch_target b γ g hr hv.1
    (white_power_stencil b ha hv.1 w hrec hg N he h1 ht)

def StableAt {α : Stable.Index} (b : Scheme α.val) (γ : ℝ) (q : Run.{u} MarkedData)
    (J : Stable.MarkedPRM α q.S.P q.S.ℱ) (H : NoiseOf q) : Prop :=
  ∀ g, Good g → Stable.Compensated J (Stable.timeMarkField 1 (amplitude b γ q.u) g)
    (fun t => H t g) ∧ Adapted q.S.ℱ (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω

theorem marked_at {α : Stable.Index} {b : Scheme α.val} {q : Run.{u} MarkedData}
    (ha : Admissible α.val γ) (hv : GoodField q) {J : Stable.MarkedPRM α q.S.P q.S.ℱ}
    (hA : q.A = fullArray J .all) {H : NoiseOf q} (hH : StableAt b γ q J H) :
    SignalAt b γ tileProjection (jumpMod α) q H := by
  have hr := limit_rep hv.1 hv.2
  have hrec : StableRecord J address (tileProjection ∘ q.A) := by rw [hA]; exact marked_recorded J
  have ht : Tests q.S.P H :=
    realized_tests ha.power ha.sub hv.1 hv.2 (b := b) (Or.inr ⟨α,J,rfl,hH⟩)
  refine ⟨hv,ht,?_⟩
  intro N g hg
  refine ⟨((hH g hg).2.1 N).mono (q.S.ℱ.le _) le_rfl,?_⟩
  intro ε he η d _ hmod
  have hI := (hH g hg).1
  rw [← lift_eq] at hI
  exact switch_target b γ g hr hv.1
    (jump_accurate (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
      (fun x => (BridgeScale.cost_scale α x).le) (stable_array hrec) .power ha hg hv.1
      (target_borel b ha hg hv.1) hI EventuallyEq.rfl he hmod)

def MassSignal {D : Type} [MeasurableSpace D] (q : Run.{u} D) (X : Paths.Process q.S.Ω)
    (μ : State) (H : NoiseOf q) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ N : ℕ, t ≤ N →
    ∀ᵐ ω ∂q.S.P, ((X t ω).mass : ℝ) =
      (μ.mass : ℝ) + H N (backward t t (1 : ℝ →ᵇ ℝ)) ω

theorem white_mass_signal {q : Run.{u} WhiteData} {X : Paths.Process q.S.Ω}
    {W : WhiteNoise q.S.P q.S.ℱ} {b : Scheme 2}
    (hp : Series.WhitePath W b γ μ X q.u)
    (w : Gaussian.Multiplier W 1 (amplitude b γ q.u)) : MassSignal q X μ w.noise := by
  intro t ht N hN
  obtain ⟨p,j,hj⟩ := (white_regularized_bounds hp le_rfl).2 t ht 1 (Or.inl rfl)
  filter_upwards [hj,white_after w t N hN 1] with ω hw he
  rw [RegularizedBounds.one_pair,RegularizedBounds.pair_heat_one] at hw
  rw [he]
  simp only [Gaussian.Multiplier.noise,dite_eq_left (backward_good t t (1 : ℝ →ᵇ ℝ))]
  exact hw

theorem marked_mass_signal {q : Run.{u} MarkedData} {X : Paths.Process q.S.Ω}
    {α : Stable.Index} {J : Stable.MarkedPRM α q.S.P q.S.ℱ} {b : Scheme α.val}
    {H : NoiseOf q} (hp : Series.MarkedPath J b γ μ X q.u)
    (hH : StableAt b γ q J H) : MassSignal q X μ H := by
  intro t ht N hN
  obtain ⟨I,hI,hj⟩ := (marked_regularized_bounds hp le_rfl).2 t ht 1 (Or.inl rfl)
  have hu : ∀ᵐ ω ∂q.S.P, ∀ s, I s ω = H s (backward t t 1) ω :=
    hI.unique (hH _ (backward_good t t 1)).1
  filter_upwards [hj,jump_after t N hN 1 hI,hu] with ω hw he hw'
  rw [RegularizedBounds.one_pair,RegularizedBounds.pair_heat_one] at hw
  rw [← hw' N,he]
  exact hw

theorem white_pre {b : Regular 2} {q : Run.{u} WhiteData} (h : White b γ μ q) :
    ∃ H : NoiseOf q, SignalAt b.val γ whiteTiles whiteModulus q H ∧
      MassSignal q q.X μ H ∧ Averaged q.S.P μ q.u H := by
  have hi := white_input h
  have ha := admissible hi
  have hv := input_good hi
  obtain ⟨_,W,hX,hA⟩ := h
  have hp : Series.WhitePath W b.val γ μ q.X q.u :=
    ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩
  obtain ⟨w,_⟩ := realized_white W b.val ha.power ha.sub hv.1 hv.2
  refine ⟨w.noise,white_at (b := b.val) ha hv hA w,
    white_mass_signal (q := q) hp w,initial_average hi ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,k,hk⟩ := hX.choose_spec f ht
  filter_upwards [hk] with ω hw t
  have hg : Good (flat f.toBoundedContinuousFunction) := flat_good f.toBoundedContinuousFunction
  simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
  exact (hw t).2.2.2

theorem marked_pre {α : Stable.Index} {b : Regular α.val}
    {q : Run.{u} MarkedData} (h : Marked α b γ μ q) :
    ∃ H : NoiseOf q, SignalAt b.val γ tileProjection (jumpMod α) q H ∧
      MassSignal q q.X μ H ∧ Averaged q.S.P μ q.u H := by
  have hi := marked_input h
  have ha := admissible hi
  have hv := input_good hi
  obtain ⟨_,J,hX,hA⟩ := h
  have hp : Series.MarkedPath J b.val γ μ q.X q.u :=
    ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩
  obtain ⟨I,hI,_⟩ := stable_limit_ramps J b.val ha.power ha.sub hv.1 hv.2
  let H : NoiseOf q := fun t g => I g t
  have hH : StableAt b.val γ q J H := hI
  refine ⟨H,marked_at (b := b.val) ha hv hA hH,
    marked_mass_signal (q := q) hp hH,initial_average hi ?_⟩
  intro f hf
  have ht : Gaussian.IsTest f := ⟨hf,f.hasCompactSupport⟩
  obtain ⟨_,Z,hZ,hk⟩ := hX.choose_spec f ht
  have hu : ∀ᵐ ω ∂q.S.P, ∀ t, Z t ω = H t (flat f.toBoundedContinuousFunction) ω :=
    hZ.unique (hI _ (flat_good f.toBoundedContinuousFunction)).1
  filter_upwards [hk,hu] with ω hw hu t
  rw [← hu t]
  exact (hw t).2.2.2

end HitLimit27

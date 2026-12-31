import L13Path
import OrderGaussian

/- The actual finite rank integral against the given W, built on the
   same filtered space. No auxiliary copies of W occur. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.SpatialInput
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open OrderChain.Smooth (Frame frame strong)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 850000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {f : ScalarField Ω} {G K : Input Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (W : WhiteNoise P F)

lemma scalar_estimate (h : FieldL2 P F T f) :
    (∫⁻ ω, ‖WalshLine.scalar W T (project R f) T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  refine (WalshLine.scalar_bound W (field R h)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  apply lintegral_mono_ae
  filter_upwards [h.mem] with ω hw
  exact path R (show Tail.Pred F f from h.pred) hw (fun _ => OrderChain.Rows.contraction R)

lemma vector_estimate (h : InputL2 P F T G) :
    (∫⁻ ω, ‖WalshLine.vector W T (project R G) T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  refine (WalshLine.vector_bound W (input R h)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  apply lintegral_mono_ae
  filter_upwards [h.mem] with ω hw
  exact path R h.pred hw (vector_row R)

lemma scalarize (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, ⟪x,WalshLine.vector W T (project R G) T ω⟫ =
      WalshLine.scalar W T (project R (coord x G)) T ω := by
  have he := Unique.scalar_congr (WalshLine.integral W T) (WalshLine.spec W T).adapt
    ((input R h).coord_mem x) (field R (h.coord_mem x)) (coords R h x)
  filter_upwards [WalshLine.test W (input R h) x,he] with ω hw he'
  exact hw.trans he'

lemma sub_input (h : InputL2 P F T G) (k : InputL2 P F T K) : InputL2 P F T (G-K) := by
  refine ⟨h.pred.sub k.pred,?_⟩
  filter_upwards [h.mem,k.mem] with ω hw kw using hw.sub kw

lemma subtract (h : InputL2 P F T G) (k : InputL2 P F T K) :
    ∀ᵐ ω ∂P, WalshLine.vector W T (project R (G-K)) T ω =
      WalshLine.vector W T (project R G) T ω - WalshLine.vector W T (project R K) T ω := by
  have h1 := input R (sub_input h k)
  have h2 := sub_input (input R h) (input R k)
  have eq (x : Space) : ∀ᵐ ω ∂P,
      ⟪x,WalshLine.vector W T (project R (G-K)) T ω⟫ =
        ⟪x,WalshLine.vector W T (project R G - project R K) T ω⟫ := by
    have hx : ∀ᵐ ω ∂P, slice (coord x (project R (G-K))) ω =ᵐ[Clock.spaceTime T]
        slice (coord x (project R G - project R K)) ω := by
      filter_upwards [diff R h k] with ω hw
      filter_upwards [hw] with p hp
      exact congrArg (fun z => ⟪x,z⟫) hp
    have he := Unique.scalar_congr (WalshLine.integral W T) (WalshLine.spec W T).adapt
      (h1.coord_mem x) (h2.coord_mem x) hx
    filter_upwards [WalshLine.test W h1 x,WalshLine.test W h2 x,he] with ω ha hb he'
    exact (ha.trans he').trans hb.symm
  filter_upwards [ae_all_iff.mpr fun i => eq (Conv.basis i),
    WalshLine.sub W (input R h) (input R k)] with ω he hw
  rw [← hw]
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,he]

def integral (T : ℝ≥0) : Integral P F T where
  a := 2
  scalar f := WalshLine.scalar W T (project R f)
  vector G := WalshLine.vector W T (project R G)
  variance := by intro G h _; simpa using vector_estimate R W h
  scalar_variance := by intro f h _; simpa using scalar_estimate R W h
  test _ h x := scalarize R W h x
  sub _ _ h k := subtract R W h k
  stop := by
    intro f h σ hs ht
    rw [stop]
    exact WalshLine.scalar_stop W (field R h) hs ht

theorem spec (T : ℝ≥0) : ProjectedWhite (integral R W T) W R.Q := by
  refine ⟨rfl,R.idempotent,R.symmetric,?_⟩
  intro f hf
  have hg := field R hf
  refine ⟨project R f,hg.pred.timeWindow 0 T,WalshLine.local_window hg,realizes R hf,?_⟩
  intro t _
  change WalshLine.scalar W T (project R f) t =ᵐ[P] _
  rw [WalshLine.scalar_eq W hg]

def sequence (T : ℝ≥0) (n : ℕ) := integral (frame n) W T

theorem sequence_spec (T : ℝ≥0) (n : ℕ) :
    ProjectedWhite (sequence W T n) W (frame n).Q :=
  spec (frame n) W T

theorem same_W_limit (hg : InputL2 P F T G) (hfin : inputEnergy P T G ≠ ∞) :
    Tendsto (fun k => vectorErr W (sequence W T k) G) atTop (𝓝 0) :=
  same_W_vector_limit (sequence_spec W T) strong hg hfin

end OrderChain.SpatialInput
#check OrderChain.SpatialInput.spec
#check OrderChain.SpatialInput.same_W_limit
#print axioms OrderChain.SpatialInput.integral
#print axioms OrderChain.SpatialInput.spec
#print axioms OrderChain.SpatialInput.same_W_limit

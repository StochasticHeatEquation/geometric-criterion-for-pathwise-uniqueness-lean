import Unified.LinearInputs16.ProjectOps
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Topology
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16.Project
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {G H : Input Ω} {f g : ScalarField Ω} {σ : Ω → ℝ≥0}
    (W : WhiteNoise P F) (Q : Spatial →L[ℝ] Spatial) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)

def scalar (T : ℝ≥0) (f : ScalarField Ω) := WalshLine.scalar W T (rep (F:=F) Q f)

def vector (T : ℝ≥0) (G : Input Ω) := WalshLine.vector W T (vrep (F:=F) (liftL Q hQ) G)

include hQ
set_option maxHeartbeats 1500000

theorem scalar_bound (hf : FieldL2 P F T f) :
    (∫⁻ ω, ‖scalar W Q T f T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  change (∫⁻ ω, ‖WalshLine.scalar W T (rep (F:=F) Q f) T ω‖ₑ ^ 2 ∂P) ≤ _
  have hr := rep_fieldL2 Q hf hQ
  refine (WalshLine.scalar_bound W hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact lintegral_mono (rep_cost Q hf.pred hQ T)

theorem vector_bound (h : InputL2 P F T G) :
    (∫⁻ ω, ‖vector W Q hQ T G T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  let q : VSpatial →L[ℝ] VSpatial := liftL Q hQ
  have hb : ∀ x, ‖q x‖ ≤ ‖x‖ := lift_bound Q hQ
  have hv := vrep_inputL2 q h hb
  change (∫⁻ ω, ‖WalshLine.vector W T (vrep (F:=F) q G) T ω‖ₑ ^ 2 ∂P) ≤ _
  refine (WalshLine.vector_bound W hv).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact lintegral_mono (vrep_cost q h.pred hb T)

theorem test (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, ⟪x,vector W Q hQ T G T ω⟫ = scalar W Q T (coord x G) T ω := by
  have hv := vrep_inputL2 (liftL Q hQ) h (lift_bound Q hQ)
  have he := Unique.scalar_congr (WalshLine.integral W T) (WalshLine.spec W T).adapt
    (hv.coord_mem x) (rep_fieldL2 Q (h.coord_mem x) hQ) (coord_rep Q hQ h x)
  filter_upwards [WalshLine.test W hv x,he] with ω ha hb
  exact ha.trans hb

theorem sub_scalar (hf : FieldL2 P F T f) (hg : FieldL2 P F T g) :
    ∀ᵐ ω ∂P, scalar W Q T (f-g) T ω = scalar W Q T f T ω - scalar W Q T g T ω := by
  have ha := rep_fieldL2 Q hf hQ
  have hb := rep_fieldL2 Q hg hQ
  have he := Unique.scalar_congr (WalshLine.integral W T) (WalshLine.spec W T).adapt
    (rep_fieldL2 Q (hf.sub hg) hQ) (ha.sub hb) (rep_sub Q hf hg)
  have hd := Unique.scalar_sub (WalshLine.integral W T) ha hb
  filter_upwards [he,hd] with ω h1 h2
  exact h1.trans h2

theorem sub (h : InputL2 P F T G) (k : InputL2 P F T H) :
    ∀ᵐ ω ∂P, vector W Q hQ T (G-H) T ω = vector W Q hQ T G T ω - vector W Q hQ T H T ω := by
  have d : InputL2 P F T (G-H) := by
    refine ⟨h.pred.sub k.pred,?_⟩
    filter_upwards [h.mem,k.mem] with ω hu hv using hu.sub hv
  have hc (i : Conv.indices) : ∀ᵐ ω ∂P,
      ⟪Conv.basis i,vector W Q hQ T (G-H) T ω⟫ =
      ⟪Conv.basis i,vector W Q hQ T G T ω - vector W Q hQ T H T ω⟫ := by
    have he : coord (Conv.basis i) (G-H) = coord (Conv.basis i) G - coord (Conv.basis i) H := by
      funext t ω y
      simp [coord,inner_sub_right]
    have hd := test W Q hQ d (Conv.basis i)
    rw [he] at hd
    filter_upwards [hd,test W Q hQ h (Conv.basis i),test W Q hQ k (Conv.basis i),
      sub_scalar W Q hQ (h.coord_mem (Conv.basis i)) (k.coord_mem (Conv.basis i))] with ω a b c e
    rw [a,e,inner_sub_right,b,c]
  filter_upwards [ae_all_iff.mpr hc] with ω hw
  apply Conv.basis.repr.injective
  ext i
  simpa only [HilbertBasis.repr_apply_apply] using hw i

theorem scalar_stop (hf : FieldL2 P F T f) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ ω, σ ω ≤ T) :
    ∀ᵐ ω ∂P, scalar W Q T (stopField (liftTime σ) f) T ω = scalar W Q T f (σ ω) ω := by
  have ha := rep_fieldL2 Q hf hQ
  have hb := rep_fieldL2 Q (Unique.stop_l2 hf hs) hQ
  have he := Unique.scalar_congr (WalshLine.integral W T) (WalshLine.spec W T).adapt
    hb (Unique.stop_l2 ha hs) (rep_stop Q hf hs)
  filter_upwards [he,WalshLine.scalar_stop W ha hs ht] with ω h1 h2
  exact h1.trans h2

def integral (T : ℝ≥0) : Integral P F T where
  vector := vector W Q hQ T
  scalar := scalar W Q T
  a := 2
  variance := by intro G h _; simpa using vector_bound W Q hQ h
  scalar_variance := by intro f h _; simpa using scalar_bound W Q hQ h
  sub _ _ h k := sub W Q hQ h k
  test _ h x := test W Q hQ h x
  stop _ h _ hs ht := scalar_stop W Q hQ h hs ht

theorem spec (T : ℝ≥0) (hi : ∀ x, Q (Q x) = Q x)
    (hs : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫) : ProjectedWhite (integral W Q hQ T) W Q := by
  refine ⟨rfl,hi,hs,fun f h => ?_⟩
  have hg := rep_fieldL2 Q h hQ
  refine ⟨rep (F:=F) Q f,hg.pred.timeWindow 0 T,WalshLine.local_window hg,rep_projects Q h,?_⟩
  intro t ht
  change WalshLine.scalar W T (rep (F:=F) Q f) t =ᵐ[P] _
  rw [WalshLine.scalar_eq W hg]

def orthogonalIntegral (T : ℝ≥0) (hi : ∀ x, Q (Q x) = Q x)
    (hs : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫) : Integral P F T :=
  integral W Q (orthogonal_contraction Q hi hs) T

theorem orthogonalSpec (T : ℝ≥0) (hi : ∀ x, Q (Q x) = Q x)
    (hs : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫) :
    ProjectedWhite (orthogonalIntegral W Q T hi hs) W Q :=
  spec W Q (orthogonal_contraction Q hi hs) T hi hs

end Unified.LinearInputs16.Project
#print axioms Unified.LinearInputs16.Project.orthogonalIntegral
#print axioms Unified.LinearInputs16.Project.orthogonalSpec
#print axioms Unified.LinearInputs16.Project.test
#print axioms Unified.LinearInputs16.Project.scalar_stop
#print axioms Unified.LinearInputs16.Project.vector_bound

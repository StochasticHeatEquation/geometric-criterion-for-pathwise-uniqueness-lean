import Unified.LinearInputs16.KLinearity
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16
open Unified.Theory10 Unified.Conv Unified.Couple.Lip Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u f : ScalarField Ω} {G : Input Ω} {L C : ℝ} {A : Heat}

theorem scalar_smul_l2 (r : ℝ) (h : FieldL2 P F T f) : FieldL2 P F T (r • f) := by
  refine ⟨h.pred.const_smul r,?_⟩
  filter_upwards [h.mem] with ω hw using hw.const_smul r

theorem input_smul_l2 (r : ℝ) (h : InputL2 P F T G) : InputL2 P F T (r • G) := by
  refine ⟨h.pred.const_smul r,?_⟩
  filter_upwards [h.mem] with ω hw using hw.const_smul r

theorem scalar_smul_ae (B : Integral P F T) (r : ℝ) (h : FieldL2 P F T f) :
    ∀ᵐ ω ∂P, B.scalar (r • f) T ω = r * B.scalar f T ω := by
  obtain ⟨x,hx⟩ := Unique.unit_vector
  have hG := Unique.embed_l2 hx h
  have h1 := B.test _ hG x
  have h2 := B.test _ hG (r • x)
  have he : coord (r • x) (Unique.embed x f) = r • f := by
    funext s ω y
    simp only [coord,real_inner_smul_left,Pi.smul_apply,smul_eq_mul]
    rw [show ⟪x,Unique.embed x f s ω y⟫ = f s ω y from congrFun (congrFun (congrFun (Unique.coord_embed hx f) s) ω) y]
  rw [Unique.coord_embed hx] at h1
  rw [he] at h2
  filter_upwards [h1,h2] with ω ha hb
  rw [← hb,real_inner_smul_left,ha]

theorem vector_smul_ae (B : Integral P F T) (r : ℝ) (h : InputL2 P F T G) :
    ∀ᵐ ω ∂P, B.vector (r • G) T ω = r • B.vector G T ω := by
  have he (x : Space) : coord x (r • G) = r • coord x G := by
    funext s ω y
    simp [coord,real_inner_smul_right]
  have hh (i : Conv.indices) : ∀ᵐ ω ∂P,
      ⟪Conv.basis i,B.vector (r • G) T ω⟫ = ⟪Conv.basis i,r • B.vector G T ω⟫ := by
    have ha := B.test _ (input_smul_l2 r h) (Conv.basis i)
    rw [he] at ha
    filter_upwards [ha,B.test _ h (Conv.basis i),scalar_smul_ae B r (h.coord_mem _)] with ω a b c
    rw [a,c,real_inner_smul_right,b]
  filter_upwards [ae_all_iff.mpr hh] with ω hw
  apply Conv.basis.repr.injective
  ext i
  simpa only [HilbertBasis.repr_apply_apply] using hw i

theorem drift_smul_plain (hc : Multiplier F D c C) (hu : PredictableField F u)
    (ω : Ω) (r : ℝ) (p : ℝ×ℝ) :
    Group16Stop.drift A c (r • u) ω p = r * Group16Stop.drift A c u ω p := by
  unfold Group16Stop.drift
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [slice,Pi.smul_apply,smul_eq_mul]
  ring

theorem K_smul_ae (B : Integral P F T) (ha : ScalarAdapted B) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hu : FieldL2 P F T u) (r : ℝ) :
    ∀ᵐ ω ∂P, slice (K B R b c (r • u)) ω =ᵐ[Clock.spaceTime T] slice (r • K B R b c u) ω := by
  have hd : drive A T b (r • u) = r • drive A T b u := by
    funext s ω y
    unfold drive
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    split_ifs
    · rw [smul_smul]
      congr 1
      ring
    · simp
  have he := vector_smul_ae B r (hu.drive_input A hb)
  rw [← hd] at he
  filter_upwards [(maps B ha R hb hc hu).2,(maps B ha R hb hc (scalar_smul_l2 r hu)).2,he] with ω h1 h2 hw
  have hLp := Lp.coeFn_smul r (B.vector (drive A T b u) T ω)
  rw [← hw] at hLp
  filter_upwards [h1,h2,hLp.filter_mono (ae_mono (time_le T))] with p hp1 hp2 hpL
  change slice (K B R b c (r • u)) ω p = r * slice (K B R b c u) ω p
  rw [hp1,hp2,value,value,drift_smul_plain hc hu.pred ω r p,hpL]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.K_smul_ae

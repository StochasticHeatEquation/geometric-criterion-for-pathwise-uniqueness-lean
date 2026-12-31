import Unified.LinearInputs16.Main
import Unified.Group16Stop.LinearStopWalsh
import Unified.TailInterface
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {W : WhiteNoise P F} {B : Integral P F T} {G : Input Ω}
  {a : Stable.Index} {N : Stable.MarkedPRM a P F} {S : Set Stable.Point}
  {J : ℝ≥0 → Ω → Space} {ι : Type*} [Countable ι] {d : HilbertBasis ι ℝ Space}

/-- Specification at the scalar level only. No vector, kernel, or solution occurs. -/
def WhiteScalar (B : Integral P F T) (W : WhiteNoise P F) : Prop :=
  B.a = 2 ∧ ∀ f, FieldL2 P F T f →
    ∃ (p : PredictableField F (timeWindow 0 T f))
      (l : LocallySquareIntegrable P (timeWindow 0 T f)),
      ∀ t ≤ T, ∀ᵐ ω ∂P, B.scalar f t ω = Real.sqrt 2 * localIntegral W p l t ω

def MarkScalar (B : Integral P F T) (N : Stable.MarkedPRM a P F) (S : Set Stable.Point) : Prop :=
  ∀ f, FieldL2 P F T f → Stable.Compensated N
    (Stable.markedSlice (fun ω s y => f s ω y) 0 T S) (B.scalar f)

theorem WhiteScalar.adapt (h : WhiteScalar B W) : ScalarAdapted B := by
  intro f hf t ht
  obtain ⟨p,l,hj⟩ := h.2 f hf
  have hp : Measurable[F t] (fun ω => Real.sqrt 2 * localIntegral W p l t ω) :=
    measurable_const.mul ((localIntegral_spec W p l).2.2.1 t).measurable
  intro E hE
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hp hE) ?_
  filter_upwards [hj t ht] with ω he
  change B.scalar f t ω ∈ E ↔ Real.sqrt 2 * localIntegral W p l t ω ∈ E
  rw [he]

theorem MarkScalar.adapt (h : MarkScalar B N S) : ScalarAdapted B := by
  intro f hf t _
  have hj := h f hf
  obtain ⟨J,hk,ha,_,_⟩ := (N.exists_compensated_iff hj.predictable).mpr hj.localCost
  intro E hE
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (ha t hE) ?_
  filter_upwards [hj.unique hk] with ω he
  change B.scalar f t ω ∈ E ↔ J t ω ∈ E
  rw [he t]

/-- A scalar read of the same noise determines the whole terminal
vector, with no need to choose the output basis used by Stop. -/
theorem WhiteScalar.identify (h : WhiteScalar B W) (hg : InputL2 P F T G)
    {hp : Tail.Pred F G} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 T G ω ≠ ∞}
    (j : Tail.Walsh W d hp hf J) :
    B.vector G T =ᵐ[P] J T := by
  have he (x : Space) : ∀ᵐ ω ∂P, ⟪x,B.vector G T ω⟫ = ⟪x,J T ω⟫ := by
    have hs := j.scalarize x
    rw [← Tail.Scalar.test_eq] at hs
    obtain ⟨p,l,hr⟩ := hs
    obtain ⟨_,_,hh⟩ := h.2 _ (hg.coord_mem x)
    filter_upwards [B.test G hg x,hr,hh T le_rfl] with ω hw hk hm
    exact hw.trans (hm.trans (hk T).symm)
  filter_upwards [ae_all_iff.mpr (fun i => he (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw]

theorem MarkScalar.identify (h : MarkScalar B N S) (hg : InputL2 P F T G)
    (j : Tail.Jump d N G 0 T S J) :
    B.vector G T =ᵐ[P] J T := by
  have he (i : ι) : ∀ᵐ ω ∂P, ⟪d i,B.vector G T ω⟫ = ⟪d i,J T ω⟫ := by
    have hi := (h _ (hg.coord_mem (d i))).unique (j.2.2 i)
    filter_upwards [B.test G hg (d i),hi] with ω hw hk
    exact hw.trans (hk T)
  filter_upwards [ae_all_iff.mpr he] with ω hw
  apply d.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw]

lemma value_congr (h : B.vector (drive A T b u) T =ᵐ[P] J T)
    (ha : ScalarAdapted B) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    ∀ᵐ ω ∂P, slice (K B R b c u) ω =ᵐ[Clock.spaceTime T] value A c u (J T) ω := by
  filter_upwards [h,(maps B ha R hb hc hu).2] with ω hw he
  filter_upwards [he] with p hp
  rw [value, ← hw]
  exact hp


/-- The same convolution as in Group16Stop.linear_stop_walsh, for every signed input. -/
theorem WhiteScalar.same_terminal (h : WhiteScalar B W) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    ∀ᵐ ω ∂P, slice (K B R b c u) ω =ᵐ[Clock.spaceTime T]
      value A c u (Group16Stop.white W A T b u) ω := by
  have hg := hu.drive_input A hb
  exact value_congr (h.identify hg (Tail.walshMap_spec Conv.basis W hg.pred hg.clock_two))
    h.adapt R hb hc hu

theorem MarkScalar.same_terminal (h : MarkScalar B N S) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u)
    (j : Tail.Jump d N (drive A T b u) 0 T S J) :
    ∀ᵐ ω ∂P, slice (K B R b c u) ω =ᵐ[Clock.spaceTime T] value A c u (J T) ω :=
  value_congr (h.identify (hu.drive_input A hb) j) h.adapt R hb hc hu

abbrev Spatial := Lp ℝ 2 (volume : Measure ℝ)

def Projects (P : Measure Ω) (T : ℝ≥0) (Q : Spatial →L[ℝ] Spatial)
    (f g : ScalarField Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
    ∃ (hf : MemLp (f s.toNNReal ω) 2 volume) (hg : MemLp (g s.toNNReal ω) 2 volume),
      hg.toLp _ = Q (hf.toLp _)

/-- An orthogonal projection of *input* space. Its definition fixes
the scalar integral against W. It does not postulate an identity for K. -/
structure ProjectedWhite (B : Integral P F T) (W : WhiteNoise P F)
    (Q : Spatial →L[ℝ] Spatial) : Prop where
  variance : B.a = 2
  idempotent : ∀ f, Q (Q f) = Q f
  symmetric : ∀ f g, ⟪Q f,g⟫ = ⟪f,Q g⟫
  scalar : ∀ f, FieldL2 P F T f → ∃ (g : ScalarField Ω)
      (p : PredictableField F (timeWindow 0 T g))
      (l : LocallySquareIntegrable P (timeWindow 0 T g)),
      Projects P T Q f g ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, B.scalar f t ω = Real.sqrt 2 * localIntegral W p l t ω

variable {Q : Spatial →L[ℝ] Spatial}
theorem ProjectedWhite.adapt (h : ProjectedWhite B W Q) : ScalarAdapted B := by
  intro f hf t ht
  obtain ⟨g,p,l,_,hj⟩ := h.scalar f hf
  have hp : Measurable[F t] (fun ω => Real.sqrt 2 * localIntegral W p l t ω) :=
    measurable_const.mul ((localIntegral_spec W p l).2.2.1 t).measurable
  intro E hE
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hp hE) ?_
  filter_upwards [hj t ht] with ω he
  change B.scalar f t ω ∈ E ↔ Real.sqrt 2 * localIntegral W p l t ω ∈ E
  rw [he]

def readNoise (T : ℝ≥0) (x : Space) (y z : ScalarField Ω) (ω : Ω) :=
  ∫ p, ⟪x p, slice y ω p - slice z ω p⟫ ∂Clock.spaceTime T

theorem projected_read (B : Integral P F T) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u)
    (x : Space) (hx : past T x = x) (hx0 : past 0 x = 0) :
    readNoise T x (K B R b c u) (pot R T c u) =ᵐ[P] B.scalar (coord x (drive A T b u)) T := by
  have h := B.test _ (hu.drive_input A hb) x
  filter_upwards [h,Past.field_eq B A b u hb hu] with ω he hr
  rw [← he,L2.inner_def,readNoise,spaceTime_eq]
  let E : Set Plane := Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ)
  rw [← integral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  apply integral_congr_ae
  have ht := past_ae T x
  have h0 := past_ae 0 x
  rw [hx] at ht
  rw [hx0] at h0
  rw [spaceTime_eq] at hr
  filter_upwards [ht,h0,Lp.coeFn_zero ℝ 2 (volume : Measure Plane),
    (ae_restrict_iff' (measurableSet_Ioc.preimage measurable_fst)).mp hr] with p ht' h0' hz h
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp]
    change ⟪x p, slice (Past.field B A b u) ω p + slice (pot R T c u) ω p -
      slice (pot R T c u) ω p⟫ = _
    rw [add_sub_cancel_right,h hp]
  rw [indicator_of_notMem hp]
  have hxz : x p = 0 := by
    by_cases hh : p.1 ≤ 0
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' Iic ((0:ℝ≥0):ℝ) from hh),hz] at h0'
      exact h0'.symm
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' Iic (T:ℝ) from
        fun hu => hp ⟨lt_of_not_ge hh,hu⟩)] at ht'
      exact ht'
  rw [hxz,inner_zero_left]

theorem ProjectedWhite.read (h : ProjectedWhite B W Q) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u)
    (x : Space) (hx : past T x = x) (hx0 : past 0 x = 0) :
    ∃ (g : ScalarField Ω) (p : PredictableField F (timeWindow 0 T g))
      (l : LocallySquareIntegrable P (timeWindow 0 T g)),
      Projects P T Q (coord x (drive A T b u)) g ∧ ∀ᵐ ω ∂P,
      readNoise T x (K B R b c u) (pot R T c u) ω = Real.sqrt 2 * localIntegral W p l T ω := by
  obtain ⟨g,p,l,hg,he⟩ := h.scalar _ ((hu.drive_input A hb).coord_mem x)
  exact ⟨g,p,l,hg,(projected_read B R hb hc hu x hx hx0).trans (he T le_rfl)⟩

theorem MarkScalar.read (h : MarkScalar B N S) (R : Rows A)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u)
    (x : Space) (hx : past T x = x) (hx0 : past 0 x = 0) :
    ∃ I, Stable.Compensated N
      (Stable.markedSlice (fun ω s y => ⟪x,drive A T b u s ω y⟫) 0 T S) I ∧
        readNoise T x (K B R b c u) (pot R T c u) =ᵐ[P] I T :=
  ⟨_,h _ ((hu.drive_input A hb).coord_mem x),projected_read B R hb hc hu x hx hx0⟩

end Unified.LinearInputs16


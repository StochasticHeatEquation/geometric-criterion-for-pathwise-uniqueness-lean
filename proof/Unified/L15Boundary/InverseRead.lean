import Unified.L15Boundary.WhiteTrial
import CMWhite

/-! Pull the *same* continuous readings and the same measure path through
the inverse edit. No second stochastic evolution is chosen. -/
noncomputable section
open Unified.Theory10.Window
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Mix
open Unified.DotTakeover.L44 Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace
namespace SHEUnified.PairFive.Separate.Absolute
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 760
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {l v : ℝ≥0} {θ η : Ω → Ω} {D : Set Ω}

structure InverseRead (W : WhiteNoise P F) (l : ℝ≥0) (θ η : Ω → Ω) : Prop where
  forward : Measurable θ
  back : Measurable η
  nonsingular : QuasiMeasurePreserving η P P
  left : Function.LeftInverse η θ
  right : Function.RightInverse η θ
  past : ∀ t, @Measurable _ _ (F t) (F t) θ
  invpast : ∀ t, @Measurable _ _ (F t) (F t) η
  changeLaw : ∃ f : Ω → ℝ≥0∞, Measurable[F l] f ∧ (∀ z, f z ≠ 0) ∧
    (∀ z, f z ≠ ∞) ∧ P.map θ = P.withDensity f
  future : ∀ A z, (Shift.white W l).value A (η z) = (Shift.white W l).value A z

namespace InverseRead
variable (e : InverseRead W l θ η)

include e in
theorem density :
    ∃ f : Ω → ℝ≥0∞, Measurable[F l] f ∧ (∀ z, f z ≠ ∞) ∧ P.map η = P.withDensity f := by
  obtain ⟨a,am,ap,af,ha⟩ := e.changeLaw
  have ma : Measurable a := am.mono (F.le l) le_rfl
  let b := (a ∘ θ)⁻¹
  have mb : Measurable[F l] b := (am.comp (e.past l)).inv
  refine ⟨b,mb,fun z => ENNReal.inv_ne_top.mpr (ap (θ z)),?_⟩
  have h := push_density (P:=P.map θ) (w:=a⁻¹) e.back (mb.mono (F.le l) le_rfl)
    (ae_of_all _ fun z => by simp [b,e.right z])
  have hi : (P.map θ).withDensity a⁻¹ = P := by
    have mul : a * a⁻¹ = 1 := by
      funext z
      exact ENNReal.mul_inv_cancel (ap z) (af z)
    rw [ha,← withDensity_mul _ ma ma.inv,mul,withDensity_one]
  have comp : η ∘ θ = id := funext e.left
  rwa [hi,Measure.map_map e.back e.forward,comp,Measure.map_id] at h

include e in
theorem transport_mart {E : Type} [MeasurableSpace E] {N : Ω → E}
    (sw : Swap P F l N D (η ⁻¹' D) θ η) {Z : ℝ≥0 → Ω → ℝ}
    (hm : Martingale (fun t : Icc l v => Z t.val) (interval F l v) P)
    (off : ∀ t ∈ Icc l v, ∀ᵐ z ∂P, z ∉ D → Z t z = 0) :
    Martingale (fun t : Icc l v => fun z => Z t.val (η z)) (interval F l v) P := by
  obtain ⟨g,mg,fg,hg⟩ := e.density
  have m0 : Measurable g := mg.mono (F.le _) le_rfl
  let w := fun z => (g z).toReal
  let G := interval F l v
  have maz (t : Icc l v) : Measurable (Z t.val) :=
    ((hm.stronglyMeasurable t).measurable.mono (G.le t) le_rfl)
  have had : StronglyAdapted G (fun t : Icc l v => fun z => Z t.val (η z)) := by
    intro t
    exact (((hm.stronglyMeasurable t).measurable).comp (e.invpast t.val)).stronglyMeasurable
  have hint (t : Icc l v) : Integrable (fun z => Z t.val (η z)) P := by
    obtain ⟨L,b⟩ := sw.inverse_bound
    have hZ : Integrable (Z t.val) ((P.restrict (η ⁻¹' D)).map η) :=
      ((hm.integrable t).restrict.smul_measure (show (L:ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top)).mono_measure b
    have hj := (integrable_map_measure (maz t).aestronglyMeasurable
      e.back.aemeasurable).mp hZ
    refine ((integrable_indicator_iff (F.le l _ sw.image)).mpr hj).congr ?_
    filter_upwards [e.nonsingular.ae (off t t.property)] with z hz
    by_cases h : z ∈ η ⁻¹' D
    · rw [indicator_of_mem h] <;> rfl
    rw [indicator_of_notMem h]
    exact (hz h).symm
  have iw (t : Icc l v) : Integrable (w * Z t.val) P := by
    have h : Integrable (Z t.val) (P.map η) :=
      (integrable_map_measure (maz t).aestronglyMeasurable e.back.aemeasurable).mpr (hint t)
    rw [hg,integrable_withDensity_iff_integrable_smul' m0
      (ae_of_all _ fun z => (fg z).lt_top)] at h
    simpa only [w,Pi.mul_def,smul_eq_mul] using h
  refine ⟨had,?_⟩
  intro r t le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le r) (hint t)
    (fun _ _ _ => (hint r).integrableOn) ?_ (had r).aestronglyMeasurable).symm
  intro B hB _
  have hc : MeasurableSet[F r.val] (θ ⁻¹' B) := e.past r.val hB
  have hb := F.le r.val _ hc
  have price (s : Icc l v) :
      (∫ z in B, Z s.val (η z) ∂P) = ∫ z in θ ⁻¹' B, (w * Z s.val) z ∂P := by
    have h := setIntegral_map (μ:=P) (g:=η) hb (maz s).aestronglyMeasurable
      e.back.aemeasurable
    have inv : η ⁻¹' (θ ⁻¹' B) = B := by
      ext z
      change θ (η z) ∈ B ↔ z ∈ B
      rw [e.right z]
    rw [inv] at h
    refine h.symm.trans ?_
    rw [hg,restrict_withDensity hb,integral_withDensity_eq_integral_toReal_smul m0
      (ae_of_all _ (fun z => (fg z).lt_top)) _] <;> rfl
  rw [price r,price t]
  have mw : StronglyMeasurable[F r.val] w :=
    (mg.ennreal_toReal.mono (F.mono r.property.1) le_rfl).stronglyMeasurable
  have cond : P[w * Z t.val | F r.val] =ᵐ[P] w * Z r.val := by
    refine (condExp_mul_of_stronglyMeasurable_left mw (iw t) (hm.integrable t)).trans ?_
    filter_upwards [hm.condExp_ae_eq le] with z hz
    exact congrArg (w z * ·) hz
  exact (integral_congr_ae (ae_restrict_of_ae cond.symm)).trans
    (setIntegral_condExp (F.le r.val) (iw t) hc)

theorem no_drift (H : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω) (t : ℝ≥0) :
    directionIntegral (0 : PlaneL) H z t = 0 := by
  have hz : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), (0 : PlaneL) p = 0 := by
    rw [← Measure.volume_eq_prod]
    exact Lp.coeFn_zero ℝ 2 volume
  unfold directionIntegral
  have e0 : ∀ᵐ s : ℝ ∂volume,
      (∫ y : ℝ, H s.toNNReal z y * (0 : PlaneL) (s,y) ∂volume) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hz] with s hs
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hs] with y hy
    rw [hy,mul_zero]
  exact (integral_congr_ae (ae_restrict_of_ae e0)).trans (integral_zero _ _)

include e in
theorem source {B : ℝ≥0 → Set ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (h : Source W l v B Z) :
    Source W l v B (fun r z => Z r (η z)) := by
  obtain ⟨g,I,U,⟨pg,ig,eq⟩,time,space,read⟩ := h
  have hp (r : ℝ≥0) : @Measurable _ _ (laterF F l r) (laterF F l r) η := by
    unfold laterF
    rw [Shift.const]
    exact e.invpast (l+r)
  let V := Shift.white W l
  let G := fun r z => g r (η z)
  have hG : PredictableField (laterF F l) G := Unified.Couple.white_pred hp pg
  have iG : LocallySquareIntegrable P G := DotCM.shift_local e.nonsingular ig
  let J := fun r z => Real.sqrt 2 * localIntegral V hG iG r z
  have noise : ∀ A z, V.value A (η z) = V.value A z + ⟪ind A,(0 : PlaneL)⟫ := by
    intro A z
    simpa using e.future A z
  have h0 := DotCM.local_shift V e.back e.nonsingular hp noise pg ig
  have eqI : ∀ᵐ z ∂P, ∀ r, I r (η z) = J r z := by
    filter_upwards [h0] with z hz r
    rw [eq]
    change Real.sqrt 2 * localIntegral V pg ig r (η z) = J r z
    rw [hz r,no_drift,add_zero] <;> rfl
  refine ⟨G,J,U ∘ η,⟨hG,iG,rfl⟩,fun t z => time t (η z),fun t z => space t (η z),?_⟩
  filter_upwards [e.nonsingular.ae read,eqI] with z hz hi r
  rw [hz r,hi (r-l)] <;> rfl

end InverseRead
end SHEUnified.PairFive.Separate.Absolute

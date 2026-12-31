import L43.Picard

/-! Compare each lower cut with zero, using one fixed solution at the
upper cap. The missing interval is exactly (0,δ]. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}

omit m in
theorem split_marks (hd : 0 < δ) (hdm : δ ≤ M) (f : Ω → ℝ≥0 → ℝ → ℝ) :
    markedSlice f 0 T (bandSet U (Ioc δ M)) -
      markedSlice f 0 T (bandSet U (Ioc 0 M)) =
        -markedSlice f 0 T (bandSet U (Ioc 0 δ)) := by
  funext z
  simp only [markedSlice,indicator,bandSet,mem_inter_iff,mem_preimage,
    mem_prod,mem_Ioc,Pi.sub_apply,Pi.neg_apply]
  split_ifs <;> simp <;> grind

include hc in
theorem split_vector (hd : 0 < δ) (hdm : δ ≤ M) (hf : FieldL2 P F T u) :
    ∀ᵐ ω ∂P,
      (op D hu hb hm hd.le T).vector (drive A T c u) T ω -
        (op D hu hb hm (le_refl 0) T).vector (drive A T c u) T ω =
      -(raw D hu hd (le_refl 0) T).vector (drive A T c u) T ω := by
  have hx := raw_jump D hu hm A hd.le hf hc
  have hy := raw_jump D hu hm A (le_refl 0) hf hc
  have hz := raw_jump D hu hd A (le_refl 0) hf hc
  have hi (i : Conv.indices) := ((hx.2.2 i).sub (hy.2.2 i))
  have hr (i : Conv.indices) := (Compensated.zero D).sub (hz.2.2 i)
  simp only [split_marks hd hdm,zero_sub] at hi hr
  filter_upwards [ae_all_iff.mpr fun i => (hi i).unique (hr i)] with ω hw
  simp only [op,corrected,sub_sub_sub_cancel_right]
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    inner_sub_right,inner_neg_right]
  exact hw i T

include hc in
theorem error_eq (hd : 0 < δ) (hdm : δ ≤ M)
    (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (hx : AtTime (op D hu hb hm hd.le T) A c u G)
    (hy : AtTime (op D hu hb hm (le_refl 0) T) A c v G) :
    ∀ᵐ ω ∂P, slice (u-v) ω =ᵐ[Clock.spaceTime T]
      slice (Past.field (op D hu hb hm hd.le T) A c (u-v) +
         -Past.field (raw D hu hd (le_refl 0) T) A c v) ω := by
  let B := op D hu hb hm hd.le T
  let C := op D hu hb hm (le_refl 0) T
  let R := raw D hu hd (le_refl 0) T
  let X := drive A T c u
  let Y := drive A T c v
  have h := B.sub _ _ (hf.drive_input A hc) (hg.drive_input A hc)
  rw [← drive_sub] at h
  filter_upwards [hx,hy,h,split_vector D hu hb hm A hc hd hdm hg,
    Past.field_eq B A c (u-v) hc (hf.sub hg),Past.field_eq R A c v hc hg]
    with ω h1 h2 h3 h4 h5 h6
  have e : B.vector X T ω - C.vector Y T ω =
      B.vector (drive A T c (u-v)) T ω - R.vector Y T ω := by
    rw [h3]
    change B.vector Y T ω - C.vector Y T ω = -R.vector Y T ω at h4
    rw [sub_eq_add_neg _ (R.vector Y T ω),← h4]
    abel
  have e1 := Lp.coeFn_sub (B.vector X T ω) (C.vector Y T ω)
  rw [e] at e1
  have e2 := Lp.coeFn_sub (B.vector (drive A T c (u-v)) T ω) (R.vector Y T ω)
  filter_upwards [h1,h2,h5,h6,ae_mono (time_le T) (e1.symm.trans e2)] with p hu' hv' hw hz he
  change slice u ω p - slice v ω p =
    slice (Past.field B A c (u-v)) ω p + -slice (Past.field R A c v) ω p
  rw [hu',hv',add_sub_add_left_eq_sub,hw,hz,← sub_eq_add_neg]
  exact he

theorem norm_neg (u : ScalarField Ω) (P : Measure Ω) (T : ℝ≥0) (η : ℝ) :
    normη P T η (-u) = normη P T η u := by
  simp only [normη,LinearInputs16.energy,LinearInputs16.cost,slice,Pi.neg_apply,mul_neg,eNorm_neg]

theorem absorb {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞)
    (h : x ≤ ENNReal.ofReal (1/2) * x + y) : x ≤ 2*y := by
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) hy,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at h'
  apply (ENNReal.toReal_le_toReal hx (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  linarith

include hu hb hm hc in
theorem stability (hd : 0 < δ) (hdm : δ ≤ M)
    (hη : 0 < η) (hr : noiseRate (capCost a M T U).toNNReal L η ≤ 1/2)
    (hx : Solves D A T U δ M c u G) (hy : Solves D A T U 0 M c v G)
    (hf : energy P T 0 u ≠ ∞) (hg : energy P T 0 v ≠ ∞) :
    normη P T η (u-v) ≤ 2 * (ENNReal.ofReal (noiseRate (second a δ).toNNReal L η) *
      normη P T η v) := by
  have eu := ne_top_of_le_ne_top hf (energy_upper u hη)
  have ev := ne_top_of_le_ne_top hg (energy_upper v hη)
  have hu' := energy_field hx.1 hη eu
  have hv' := energy_field hy.1 hη ev
  obtain ⟨X,hX⟩ := rep_exists hx.1 eu
  obtain ⟨Y,hY⟩ := rep_exists hy.1 ev
  have he := rep_finite (sub_pred hx.1 hy.1) (rep_sub hX hY)
  let B := op D hu hb hm hd.le T
  let R := raw D hu hd (le_refl 0) T
  have hv := noise_norm R A hc hv' hη ev
  have hw := noise_norm B A hc (hu'.sub hv') hη he
  have hs := error_eq D hu hb hm A hc hd hdm hu' hv'
    (at_time D hu hb hm A hc hd.le hu' hx.2.2) (at_time D hu hb hm A hc le_rfl hv' hy.2.2)
  have h1 := Past.field_pred B A c (u-v) hc (hu'.sub hv') (op_adapted D hu hb hm hd.le T)
  have h2 := Past.field_pred R A c v hc hv' (raw_spec D hu hd (le_refl 0) T).adapt
  have hh := norm_add (P := P) h1
    (show PredictableField F (-Past.field R A c v) from Measurable.neg h2) T η
  rw [norm_neg] at hh
  rw [← op_rate D hu hb hm hd.le T] at hr
  refine absorb (ENNReal.rpow_ne_top_of_nonneg (by norm_num) he)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ev)) ?_
  exact (norm_congr η hs).le.trans (hh.trans (add_le_add
    (hw.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _)) hv))

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.stability

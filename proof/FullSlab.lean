import Unified.Local20.StablePositive

/-! Full-slab conditional means on the original probability space.
The localization below exhausts the line by unit intervals. The constants
used to unweight L¹ sections are local and do not enter the error bound.
Adapted from Local20.Rectangle, FieldMean and Given at 710c9d1. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv

def band (j : ℤ) : Set (ℝ × ℝ) := univ ×ˢ Icc (j:ℝ) ((j:ℝ) + 1)

theorem band_meas (j : ℤ) : MeasurableSet (band j) :=
  MeasurableSet.univ.prod measurableSet_Icc

abbrev piece (j : ℤ) := slab.restrict (band j)

theorem cover : (⋃ j : ℤ, band j) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨⌊x.2⌋, mem_univ _, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem all_pieces (p : ℝ × ℝ → Prop) (h : ∀ j, ∀ᵐ z ∂piece j, p z) : ∀ᵐ z ∂slab, p z := by
  have t := (ae_restrict_iUnion_iff (μ := slab) band p).mpr h
  rwa [cover, Measure.restrict_univ] at t

local instance piece_probability (j : ℤ) : IsProbabilityMeasure (piece j) := by
  constructor
  rw [piece, slab, band, ← Measure.prod_restrict, Measure.restrict_univ,
    ← univ_prod_univ, Measure.prod_prod]
  norm_num [slabTime, Real.volume_Icc]

theorem piece_ae (j : ℤ) :
    ∀ᵐ z ∂piece j, z.1 ∈ Icc (0:ℝ) 1 ∧ |z.2| ≤ |(j:ℝ)| + 1 := by
  filter_upwards [ae_restrict_of_ae slab_time_ae, ae_restrict_mem (band_meas j)]
    with p ht hb
  refine ⟨ht, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [neg_le_abs (j:ℝ), hb.2.1]
  · linarith [le_abs_self (j:ℝ), hb.2.2]

theorem piece_lower (j : ℤ) : ∃ c : ℝ, 0 < c ∧ ∀ᵐ p ∂piece j, c ≤ weight p := by
  obtain ⟨c,hc,he⟩ := compact_min (show (0:ℝ) ≤ |(j:ℝ)| + 1 by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [piece_ae j] with p hp
  exact (he p hp.1 hp.2).trans (mul_le_of_le_one_left (weight_pos hp.1.2 p.2).le (decay_le p))

section Localized
variable (j : ℤ)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Filtration ℝ≥0 m} {X : Ω → Field}

omit [IsFiniteMeasure P] in
theorem piece_integrable (hx : FiniteWeighted P 2 X)
    (hm : AEStronglyMeasurable (Function.uncurry X) (P.prod (piece j))) :
    Integrable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2) (P.prod (piece j)) ∧
    Integrable (Function.uncurry X) (P.prod (piece j)) := by
  have hw : Integrable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2) (P.prod (piece j)) := by
    have h : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ => weight q.2 * X q.1 q.2)
        (P.prod (piece j)) := (measurable_weight.comp measurable_snd).aestronglyMeasurable.mul hm
    refine ⟨h, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ h.eNorm]
    refine (lintegral_mono_ae ?_).trans_lt hx.integrable.hasFiniteIntegral
    filter_upwards [hx.meas,hx.finite] with ω hω hf
    have hs : Measurable (weight • X ω) := measurable_weight.smul hω
    change (∫⁻ p, ‖(weight • X ω) p‖ₑ ∂piece j) ≤ ‖normAt 2 X ω‖ₑ
    rw [← eLpNorm_one_eq_lintegral_eNorm hs.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := slab))).trans_eq ?_)
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hs.aestronglyMeasurable,
      normAt,Real.eNorm_of_nonneg (wNorm_nonneg _ _),wNorm,ENNReal.ofReal_toReal hf]
    norm_num
  obtain ⟨c,hc,hmin⟩ := piece_lower j
  refine ⟨hw, (hw.norm.const_mul c⁻¹).mono' hm ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae hmin] with q hq
  simp only [Function.uncurry, norm_mul]
  rw [Real.norm_of_nonneg (hc.le.trans hq),← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) ((le_inv_mul_iff₀ hc).mpr
    (by rw [mul_one]; exact hq) : 1 ≤ c⁻¹ * weight q.2)

omit [IsFiniteMeasure P] in
theorem piece_pred_integrable (hx : FiniteWeighted P 2 X)
    (p : Tail.Pred F (readField X)) :
    Integrable (Function.uncurry X) (P.prod (piece j)) := by
  apply (piece_integrable j hx ?_).2
  refine p.meas.aestronglyMeasurable.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae (piece_ae j)] with q hq
  simp only [readField, Real.coe_toNNReal _ hq.1.1, Prod.mk.eta, Function.uncurry]


end Localized

variable {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {V H : Ω → Field}
    {S : Ω → Hilbert} {M : ℝ≥0 → Ω → Hilbert}

theorem full_integrable_sections [IsFiniteMeasure P] (hx : FiniteWeighted P 2 V)
    (p : Tail.Pred F (readField V)) :
    ∀ᵐ z ∂slab, Integrable (fun ω => V ω z) P :=
  all_pieces _ fun j => (piece_pred_integrable j hx p).prod_left_ae

variable [IsProbabilityMeasure P]

theorem full_conditional (hv : FiniteWeighted P 2 V) (p : Tail.Pred F (readField V))
    (hh : FiniteWeighted P 2 H)
    (hm : Measurable (Function.uncurry H)) (h0 : ∀ z, Measurable[F 0] (fun ω => H ω z))
    (hs : Integrable S P) (he : ∀ᵐ ω ∂P, S ω =ᵐ[slab] weight • H ω)
    (hj : Integrable (M 1) P) (hu : Mild P S M V)
    (hc : P[S + M 1 | F 0] =ᵐ[P] S) (hs0 : Measurable[F 0] S) :
    ∀ᵐ z ∂slab, P[fun ω => V ω z | F 0] =ᵐ[P] fun ω => H ω z := by
  apply all_pieces
  intro j
  let R := fun q : Ω × ℝ × ℝ => readField V q.2.1.toNNReal q.1 q.2.2
  have hr : Measurable R := p.meas
  have hr' (ω : Ω) (z : ℝ × ℝ) (hz : z.1 ∈ Icc (0:ℝ) 1) : R (ω,z) = V ω z := by
    simp only [R,readField,Real.coe_toNNReal _ hz.1,Prod.mk.eta]
  have hr'' : R =ᵐ[P.prod (piece j)] Function.uncurry V := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae (piece_ae j)]
      with q hq using hr' q.1 q.2 hq.1
  obtain ⟨hwv,hiv⟩ := piece_integrable j hv (hr.aestronglyMeasurable.congr hr'')
  obtain ⟨hwh,hih⟩ := piece_integrable j hh hm.aestronglyMeasurable
  let X := fun q : Ω × ℝ × ℝ => weight q.2 * (R q - H q.1 q.2)
  have hx : Measurable X := (measurable_weight.comp measurable_snd).mul (hr.sub hm)
  have hi : Integrable X (P.prod (piece j)) := by
    apply (hwv.sub hwh).congr
    filter_upwards [hr''] with q hq
    simp only [X, hq, Function.uncurry, mul_sub, Pi.sub_apply]
  have hj0 : P[M 1 | F 0] =ᵐ[P] 0 := by
    have h := condExp_sub (hs.add hj) hs (F 0)
    rw [add_sub_cancel_left,condExp_of_stronglyMeasurable (F.le 0) hs0.stronglyMeasurable hs] at h
    filter_upwards [h,hc] with ω hw hw'
    rw [hw,Pi.sub_apply,hw',sub_self,Pi.zero_apply]
  have hjx : ∀ᵐ ω ∂P, M 1 ω =ᵐ[piece j] fun z => X (ω,z) := by
    filter_upwards [hu,he] with ω hω hω'
    filter_upwards [ae_restrict_of_ae hω,ae_restrict_of_ae hω',
      ae_restrict_of_ae (Lp.coeFn_add (S ω) (M 1 ω)),(piece_ae j)] with z h1 h2 h3 hz
    change (S ω + M 1 ω : Hilbert) z = weight z * V ω z at h1
    change S ω z = weight z * H ω z at h2
    rw [h3, Pi.add_apply,h2] at h1
    change M 1 ω z = weight z * (R (ω,z) - H ω z)
    rw [hr' ω z hz.1, mul_sub, ← h1, add_sub_cancel_left]
  have hh0 := section_conditional (F.le 0) (band_meas j) hj hjx hx hi hj0
  filter_upwards [hh0,(piece_ae j),hiv.prod_left_ae,hih.prod_left_ae] with z hz hzt hvi hhi
  let v := fun ω => V ω z
  let w := fun ω => H ω z
  have heq : (fun ω => X (ω,z)) = weight z • (v - w) := by
    funext ω
    simp [X, hr' ω z hzt.1,v,w]
  rw [heq] at hz
  have hd := condExp_sub (show Integrable v P from hvi) (show Integrable w P from hhi) (F 0)
  rw [condExp_of_stronglyMeasurable (F.le 0) (h0 z).stronglyMeasurable hhi] at hd
  filter_upwards [hz,condExp_smul (μ := P) (weight z) (v - w) (F 0),hd] with ω h1 h2 h3
  rw [h2,Pi.smul_apply,h3,Pi.sub_apply,smul_eq_mul,Pi.zero_apply] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (weight_pos hzt.1.2 z.2).ne')


variable {X Y b J : Ω → Field} {ξ : Ω → FiniteMeasure ℝ}

theorem full_field_mean (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X) (hj : Integrable (M 1) P)
    (hc : P[start ξ + M 1 | F 0] =ᵐ[P] start ξ) :
    ∀ᵐ z ∂slab, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have hm := hξ.mono (F.le 0) le_rfl
  refine full_conditional hx p (initial_field_finite hm hi) (initial_field_meas hm)
    (fun z => ?_) (start_int hm hi) (ae_of_all _ fun ω => init_weighted (ξ ω))
    hj hu hc (start_meas hξ)
  let : MeasurableSpace Ω := F 0
  exact (initial_field_meas hξ).comp (measurable_id.prodMk measurable_const)

theorem full_positive_sections (p : Tail.Pred F (readField X)) (h : Positive P X) :
    ∀ᵐ z ∂slab, ∀ᵐ ω ∂P, 0 ≤ X ω z := by
  have hh : ∀ᵐ z ∂slab, ∀ᵐ ω ∂P, 0 ≤ readField X z.1.toNNReal ω z.2 := by
    refine (Measure.ae_ae_comm (p := fun ω (z : ℝ × ℝ) => 0 ≤ readField X z.1.toNNReal ω z.2)
      (measurableSet_le measurable_const p.meas)).mp ?_
    filter_upwards [h] with ω hw
    filter_upwards [hw,slab_time_ae] with z hz ht
    simpa only [readField,Real.coe_toNNReal _ ht.1,Prod.mk.eta] using hz
  filter_upwards [hh,slab_time_ae] with z hz ht
  simpa only [readField,Real.coe_toNNReal _ ht.1,Prod.mk.eta] using hz

theorem full_signed_domination (p : Tail.Pred F (readField X)) (q : Tail.Pred F (readField Y))
    (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (hp : Positive P X) (hq : Positive P Y)
    (hX : ∀ᵐ z ∂slab, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => H ω z)
    (hY : ∀ᵐ z ∂slab, P[fun ω => Y ω z | F 0] =ᵐ[P] fun ω => J ω z) :
    ∀ᵐ z ∂slab, ∀ᵐ ω ∂P, P[fun w => |(X-Y) w z| | F 0] ω ≤ (H+J) ω z := by
  filter_upwards [full_positive_sections p hp,full_positive_sections q hq,hX,hY,
    full_integrable_sections hx p,full_integrable_sections hy q]
    with z h1 h2 h3 h4 hi hj
  let x := fun ω => X ω z
  let y := fun ω => Y ω z
  have hix : Integrable x P := hi
  have hiy : Integrable y P := hj
  have he : (fun w => |(X-Y) w z|) ≤ᵐ[P] (x + y) := by
    filter_upwards [h1,h2] with ω hw hw'
    change |X ω z - Y ω z| ≤ X ω z + Y ω z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  filter_upwards [condExp_mono (m := F 0) (hix.sub hiy).abs (hix.add hiy) he,
    condExp_add hix hiy (F 0),h3,h4] with ω hv ha hb hc
  exact hv.trans_eq (ha.trans (congrArg₂ (· + ·) hb hc))

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [F.IsComplete P] [F.IsRightContinuous]

theorem full_jump_mean {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    {B : ℝ} (hB : 0 ≤ B) (hb : Coefficient P B b) (pb : Tail.Pred F (readField b))
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X) (j : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M) :
    ∀ᵐ z ∂slab, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have pc := linear_pred pb p
  have hc := linear_clock_mean a.property.1 a.property.2.le hB hb hx
  have hj := (jump_center j (driver_pred pc) MeasurableSet.univ hc (G := univ) MeasurableSet.univ).1
  exact full_field_mean hξ hi hx p hu hj (jump_conditional_mean hB hb hx pc j
    (start_meas hξ) (start_int (hξ.mono (F.le 0) le_rfl) hi))

theorem full_walsh_mean {W : WhiteNoise P F}
    (hξ : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b) (pb : Tail.Pred F (readField b))
    (hx : FiniteWeighted P 2 X) (p : Tail.Pred F (readField X))
    (hu : Mild P (start ξ) M X)
    (j : Tail.Walsh W e (driver_pred (linear_pred pb p))
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx) M) :
    ∀ᵐ z ∂slab, P[fun ω => X ω z | F 0] =ᵐ[P] fun ω => initialField ξ ω z := by
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b X ω) := by
    filter_upwards [hb.meas,hx.meas] with ω h k using h.mul k
  have hj := (linear_half (by norm_num) le_rfl hb hx (walsh_moment j hm)
    ((j.1 1).mono (F.le _) le_rfl)).1
  exact full_field_mean hξ hi hx p hu hj (walsh_conditional_mean hb hx (linear_pred pb p) j
    (start_meas hξ) (start_int (hξ.mono (F.le 0) le_rfl) hi))


end Unified.Local20.DC30
end
#check Unified.Local20.DC30.all_pieces
#print axioms Unified.Local20.DC30.all_pieces
#check Unified.Local20.DC30.piece_integrable
#print axioms Unified.Local20.DC30.piece_integrable
#check Unified.Local20.DC30.full_integrable_sections
#print axioms Unified.Local20.DC30.full_integrable_sections
#check Unified.Local20.DC30.full_conditional
#print axioms Unified.Local20.DC30.full_conditional
#check Unified.Local20.DC30.full_field_mean
#print axioms Unified.Local20.DC30.full_field_mean
#check Unified.Local20.DC30.full_positive_sections
#print axioms Unified.Local20.DC30.full_positive_sections
#check Unified.Local20.DC30.full_signed_domination
#print axioms Unified.Local20.DC30.full_signed_domination
#check Unified.Local20.DC30.full_jump_mean
#print axioms Unified.Local20.DC30.full_jump_mean
#check Unified.Local20.DC30.full_walsh_mean
#print axioms Unified.Local20.DC30.full_walsh_mean

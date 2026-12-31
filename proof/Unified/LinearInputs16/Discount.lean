import Unified.LinearInputs16.Atom
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

def mask (T : ℝ≥0) (η : ℝ) :=
  (Prod.fst ⁻¹' Ioc (0 : ℝ) (T:ℝ)).indicator (w (η/2))

lemma mask_small (T : ℝ≥0) (hη : 0 < η) (p : Plane) : ‖mask T η p‖ ≤ 1 := by
  unfold mask
  by_cases h : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (T:ℝ)
  · rw [indicator_of_mem h,Real.norm_of_nonneg (wp _ _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) h.1.le)
  · rw [indicator_of_notMem h,norm_zero]; norm_num

lemma mask_mem (T : ℝ≥0) (hη : 0 < η) (Y : Space) :
    MemLp (fun p => mask T η p * Y p) 2 volume := by
  have hm : Measurable (mask T η) := (wm (η/2)).indicator (measurableSet_Ioc.preimage
    (measurable_fst : Measurable (@Prod.fst ℝ ℝ)))
  refine (Lp.memLp Y).mono ((show Measurable (mask T η) from hm).aestronglyMeasurable.mul
    (Lp.memLp Y).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_small T hη p)

def discount (T : ℝ≥0) (hη : 0 < η) (Y : Space) : Space :=
  (mask_mem T hη Y).toLp _

lemma disc_ae (T : ℝ≥0) (hη : 0 < η) (Y : Space) :
    ⇑(discount T hη Y) =ᵐ[volume] fun p => mask T η p * Y p := (mask_mem T hη Y).coeFn_toLp

lemma disc_le (T : ℝ≥0) (hη : 0 < η) (Y : Space) : ‖discount T hη Y‖ ≤ ‖Y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [disc_ae T hη Y] with p hp
  rw [hp,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_small T hη p)

lemma disc_meas (T : ℝ≥0) (hη : 0 < η) : Measurable (discount T hη) := by
  apply Continuous.measurable
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [disc_ae T hη Y,disc_ae T hη Z,Lp.coeFn_sub (discount T hη Y) (discount T hη Z),
    Lp.coeFn_sub Y Z] with p hy hz hs hw
  rw [hs,hw,Pi.sub_apply,Pi.sub_apply,hy,hz,← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_small T hη p)

lemma disc_inner (T : ℝ≥0) (hη : 0 < η) (X Y : Space) :
    ⟪X, discount T hη Y⟫ = ⟪discount T hη X,Y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [disc_ae T hη X,disc_ae T hη Y] with p hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

lemma disc_smul (T : ℝ≥0) (hη : 0 < η) (Y : Space) (z : ℝ) :
    discount T hη (z • Y) = z • discount T hη Y := by
  apply Lp.ext
  filter_upwards [disc_ae T hη Y,disc_ae T hη (z • Y),Lp.coeFn_smul z Y,
    Lp.coeFn_smul z (discount T hη Y)] with p h hz h1 h2
  rw [hz,h1,h2,Pi.smul_apply,Pi.smul_apply,h,smul_eq_mul,smul_eq_mul]
  ring

def weighted (T : ℝ≥0) (hη : 0 < η) (G : Input Ω) : Input Ω :=
  fun s ω y => discount T hη (G s ω y)

lemma weighted_mem (hη : 0 < η) {G : Input Ω} (h : InputL2 P F T G) :
    InputL2 P F T (weighted T hη G) := by
  have hm : Tail.Pred F (weighted T hη G) := h.pred.comp (disc_meas T hη)
  refine ⟨hm, ?_⟩
  filter_upwards [h.mem] with ω hw
  exact hw.mono (slice_meas hm ω).aestronglyMeasurable (ae_of_all _ fun _ => disc_le T hη _)

lemma commute (B : Integral P F T) (hη : 0 < η) {G : Input Ω} (h : InputL2 P F T G) :
    ∀ᵐ ω ∂P, discount T hη (B.vector G T ω) = B.vector (weighted T hη G) T ω := by
  filter_upwards [ae_all_iff.mpr (fun i => B.test G h (discount T hη (Conv.basis i))),
    ae_all_iff.mpr (fun i => B.test _ (weighted_mem hη h) (Conv.basis i))] with ω ht hs
  apply Conv.basis.repr.injective
  ext i
  have he : coord (Conv.basis i) (weighted T hη G) = coord (discount T hη (Conv.basis i)) G := by
    funext s v y
    exact disc_inner T hη _ _
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,disc_inner,ht i,hs i,he]

lemma disc_cost (T : ℝ≥0) (hη : 0 < η) (Y : Space) :
    ‖discount T hη Y‖ₑ ^ 2 = cost T η Y := by
  rw [← full_sq,cost,spaceTime_eq,← lintegral_indicator (measurableSet_Ioc.preimage measurable_fst)]
  apply lintegral_congr_ae
  filter_upwards [disc_ae T hη Y] with p hp
  rw [hp,mask]
  by_cases h : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (T:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,eNorm_zero,zero_pow (by decide : 2 ≠ 0)]

def factor (η L : ℝ) := ENNReal.ofReal L ^ 2 * ENNReal.ofReal (coeff / Real.sqrt η)

lemma factor_fin (η L : ℝ) : factor η L ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

lemma drive_cost (A : Heat) (hb : Multiplier F D b L) (hη : 0 < η) (T : ℝ≥0) (u : ScalarField Ω) (ω : Ω) :
    (∫⁻ p, ‖slice (weighted T hη (drive A T b u)) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤
      factor η L * cost T η (slice u ω) := by
  rw [cost_eq,← lintegral_const_mul' _ _ (factor_fin η L),spaceTime_eq]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have h0 := Real.toNNReal_pos.mpr hp.1
  have hu : ‖b p.1.toNNReal ω p.2‖ₑ ≤ ENNReal.ofReal L := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb.bound _ _ _)
  have ha := atom_discount A hη T p.1.toNNReal p.2
  rw [Real.coe_toNNReal _ hp.1.le,Prod.mk.eta] at ha
  simp only [weighted,slice,drive,ite_eq_left h0,disc_smul,eNorm_smul,eNorm_mul,mul_pow,disc_cost]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hu 2) zero_le)
    ha zero_le zero_le).trans_eq (by unfold factor; ring)

def energy (P : Measure Ω) (T : ℝ≥0) (η : ℝ) (u : ScalarField Ω) :=
  ∫⁻ ω, cost T η (slice u ω) ∂P

theorem noise_bound (B : Integral P F T) (A : Heat) (hb : Multiplier F D b L) (hu : FieldL2 P F T u)
    (hη : 0 < η) (hf : energy P T η u ≠ ∞) :
    (∫⁻ ω, cost T η (B.vector (drive A T b u) T ω) ∂P) ≤
      (B.a : ℝ≥0∞) * (factor η L * energy P T η u) := by
  have hi := hu.drive_input A hb
  let G := weighted T hη (drive A T b u)
  have he : (∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≤
      factor η L * energy P T η u := by
    rw [energy,← lintegral_const_mul' _ _ (factor_fin η L)]
    exact lintegral_mono (drive_cost A hb hη T u)
  have hv := B.variance G (weighted_mem hη hi) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (factor_fin η L) hf) he)
  refine le_trans (le_of_eq ?_) (hv.trans (mul_le_mul_of_nonneg_left he zero_le))
  apply lintegral_congr_ae
  filter_upwards [commute B hη hi] with ω hw
  rw [← disc_cost T hη,hw]
end Unified.LinearInputs16


import Unified.DotTakeover.Group13AbsorbingCap
import SheTheorem.ConvolutionEnergy

/-! Heat bridge estimate and the actual capped weighted input. The weight
operator need only be bounded for fixed n. The input clock bound is uniform
in n, the pole and the start. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Tail Unified.Stable Unified.Local17.Backward
open scoped NNReal ENNReal Unified.Conv
noncomputable section

namespace Group13.Absorbing

/- The source completion-of-the-square lemma in SheTheorem.HeatKernel
is private. Use the same algebra for the output kernel. -/
theorem bridge_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  have hst : 0 < s + t := add_pos hs ht
  have hv : 0 < s * t / (s + t) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) =
      Real.sqrt (2 * Real.pi * (s + t)) * Real.sqrt (2 * Real.pi * (s * t / (s + t))) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * s by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * (s + t) by positivity)]
    congr 1
    field_simp [hst.ne']
  have hexp : -(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t) =
      -(x - z) ^ 2 / (2 * (s + t)) +
        -((t * x + s * z) / (s + t) - y) ^ 2 / (2 * (s * t / (s + t))) := by
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  simp only [heatKernel, ite_eq_left hs, ite_eq_left ht, ite_eq_left hst, ite_eq_left hv]
  calc
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t)) := by
          rw [Real.exp_add, mul_inv_rev]
          ring
    _ = _ := by
      rw [hnorm, hexp, Real.exp_add, mul_inv_rev]
      ring


def bridge (x v z : ℝ) (p : ℝ × ℝ) : ℝ :=
  heatKernel (1-p.1) (x-p.2) * heatKernel (p.1-v) (p.2-z)

def invLag (v s : ℝ) :=
  (Ioo v 1).indicator (fun r => ENNReal.ofReal (Real.sqrt (1-r))⁻¹) s

def massFactor := (Real.sqrt (4*Real.pi))⁻¹

def bridgeCost : ℝ≥0∞ := ENNReal.ofReal massFactor * (2 + 2)

theorem bridgeCost_finite : bridgeCost ≠ ∞ := by unfold bridgeCost; finiteness

theorem lag_meas (v : ℝ) : Measurable (invLag v) := by
  unfold invLag
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

theorem inv_width {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a*b/(a+b)))⁻¹ ≤ (Real.sqrt a)⁻¹ + (Real.sqrt b)⁻¹ := by
  have h : Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  rw [Real.sqrt_div (mul_pos ha hb).le,Real.sqrt_mul ha.le,inv_div]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by field_simp; ring)

theorem massFactor_zero {d : ℝ} (hd : 0 < d) :
    heatKernel (2*d) 0 = massFactor * (Real.sqrt d)⁻¹ := by
  simp only [heatKernel,ite_eq_left (show 0 < 2*d by positivity),
    zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
  rw [show 2 * Real.pi * (2*d) = 4*Real.pi*d by ring, Real.sqrt_mul (by positivity),
    mul_inv,massFactor]

theorem bridge_meas (x v z : ℝ) : Measurable (bridge x v z) := by
  have hm : Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
    unfold heatKernel
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  exact (hm.comp (show Measurable (fun p : ℝ × ℝ => (1-p.1,x-p.2)) by fun_prop)).mul
    (hm.comp (show Measurable (fun p : ℝ × ℝ => (p.1-v,p.2-z)) by fun_prop))


theorem heat_square {d : ℝ} (hd : 0 < d) (m : ℝ) :
    (∫⁻ y, ENNReal.ofReal (heatKernel d (m-y) ^ 2)) =
      ENNReal.ofReal (heatKernel (2*d) 0) := by
  rw [← integral_sq_heatKernel_sub hd m]
  exact (ofReal_integral_eq_lintegral_ofReal (memLp_two_heatKernel_sub hd m).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem bridge_slice (x v z s : ℝ) :
    (∫⁻ y, ENNReal.ofReal (bridge x v z (s,y) ^ 2)) ≤
      ENNReal.ofReal (heatKernel (1-v) (x-z) ^ 2) *
        (ENNReal.ofReal massFactor * (invLag v s + invLag v (1+v-s))) := by
  by_cases hs : s ∈ Ioo v 1
  · have ha := sub_pos.mpr hs.2
    have hb := sub_pos.mpr hs.1
    let d := (1-s)*(s-v)/(1-s+(s-v))
    let m := ((s-v)*x+(1-s)*z)/(1-s+(s-v))
    have hd : 0 < d := by unfold d; positivity
    have he (y : ℝ) : bridge x v z (s,y) =
        heatKernel (1-v) (x-z) * heatKernel d (m-y) := by
      unfold bridge
      dsimp only
      rw [bridge_product ha hb]
      unfold d m
      rw [show 1-s+(s-v) = 1-v by ring]
    have hi : 1+v-s ∈ Ioo v 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    simp_rw [he,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heat_square hd m,
      massFactor_zero hd, ENNReal.ofReal_mul (by unfold massFactor; positivity),
      invLag, indicator_of_mem hs,invLag,indicator_of_mem hi,
      show 1-(1+v-s) = s-v by ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_right (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (inv_width ha hb)) _) _
  · have he (y : ℝ) : bridge x v z (s,y) = 0 := by
      by_cases ha : 0 < 1-s
      · have hb : ¬ 0 < s-v := fun h => hs ⟨sub_pos.mp h,sub_pos.mp ha⟩
        simp [bridge,heatKernel,hb]
      simp [bridge,heatKernel,ha]
    simp [he]

theorem lag_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∫⁻ r, invLag v r) ≤ 2 := by
  obtain ⟨hi,he⟩ := invSqrt_lag_interval hv' (le_refl _)
  have hp : 0 ≤ᵐ[volume.restrict (Ioo v 1)] (fun r => (Real.sqrt (1-r))⁻¹) :=
    ae_of_all _ fun r => inv_nonneg.mpr (Real.sqrt_nonneg _)
  unfold invLag
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hi hp,he,
    sub_self,Real.sqrt_zero,sub_zero,← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by norm_num)
    (Real.sqrt_le_one.mpr (sub_le_self _ hv)))

theorem bridge_energy (x : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (z : ℝ) :
    (∫⁻ p, ENNReal.ofReal (bridge x v z p ^ 2)) ≤
      ENNReal.ofReal (heatKernel (1-v) (x-z) ^ 2) * bridgeCost := by
  have hm : Measurable (fun p => ENNReal.ofReal (bridge x v z p ^ 2)) :=
    ((bridge_meas x v z).pow_const (2:ℕ)).ennreal_ofReal
  rw [Measure.volume_eq_prod ℝ ℝ,lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono (bridge_slice x v z)).trans ?_
  have hneg : MeasurePreserving (fun y : ℝ => (-1:ℝ)*y) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left (by norm_num : (-1:ℝ) ≠ 0)]
    simp
  have href : MeasurePreserving (fun y : ℝ => 1+v-y) volume volume := by
    simpa only [Function.comp_def,neg_one_mul,sub_eq_add_neg] using
      (measurePreserving_add_left volume (1+v)).comp hneg
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (lag_meas v),
    href.lintegral_comp (lag_meas v)]
  have hb := lag_bound hv hv'
  exact mul_le_mul_right (mul_le_mul_right (add_le_add hb hb) _) _

def poleWeight (x : ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  if p.1 ≤ (cutoff n : ℝ) then heatKernel (1-p.1) (x-p.2) else 0

def weightBound (n : ℕ) :=
  (Real.sqrt (2*Real.pi*(1-(cutoff n:ℝ))))⁻¹

theorem poleWeight_meas (x : ℝ) (n : ℕ) : Measurable (poleWeight x n) := by
  unfold poleWeight heatKernel
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const
    (measurable_const.sub measurable_fst)) ?_ measurable_const
  fun_prop

theorem poleWeight_bound (x : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    ‖poleWeight x n p‖ ≤ weightBound n := by
  unfold poleWeight weightBound
  split
  · rename_i he
    have ha : 0 < 1 - (cutoff n:ℝ) := sub_pos.mpr (by exact_mod_cast cutoff_strict n)
    have hl := sub_le_sub_left he (1:ℝ)
    have ht := ha.trans_le hl
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    refine (heatKernel_le_at_zero ht _).trans ?_
    simp only [heatKernel,ite_eq_left ht,zero_pow (by decide : 2 ≠ 0),neg_zero,
      zero_div,Real.exp_zero,mul_one]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (by positivity)))
  rw [norm_zero]
  positivity

theorem weight_mem (x : ℝ) (n : ℕ) (f : Conv.Space) :
    MemLp (fun p => poleWeight x n p * f p) 2 volume := by
  have hm := (poleWeight_meas x n).mul (Lp.stronglyMeasurable f).measurable
  refine (((Lp.memLp f).norm).const_mul (weightBound n)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (poleWeight_bound x n p) (norm_nonneg _)

def weighted (x : ℝ) (n : ℕ) (f : Conv.Space) : Conv.Space := (weight_mem x n f).toLp _

theorem weighted_ae (x : ℝ) (n : ℕ) (f : Conv.Space) :
    weighted x n f =ᵐ[volume] fun p => poleWeight x n p * f p :=
  (weight_mem x n f).coeFn_toLp

def weightLinear (x : ℝ) (n : ℕ) : Conv.Space →ₗ[ℝ] Conv.Space where
  toFun := weighted x n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [weighted_ae x n (f+g),weighted_ae x n f,weighted_ae x n g,
      Lp.coeFn_add (weighted x n f) (weighted x n g),Lp.coeFn_add f g] with p ha hb hc hd he
    rw [ha,hd,Pi.add_apply,hb,hc,he,Pi.add_apply,mul_add]
  map_smul' c f := by
    change weighted x n (c • f) = c • weighted x n f
    apply Lp.ext
    filter_upwards [weighted_ae x n (c • f),weighted_ae x n f,
      Lp.coeFn_smul c (weighted x n f),Lp.coeFn_smul c f] with p ha hb hc hd
    rw [ha,hc,Pi.smul_apply,hb,hd,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def weightOp (x : ℝ) (n : ℕ) : Conv.Space →L[ℝ] Conv.Space :=
  (weightLinear x n).mkContinuous (weightBound n) (by
    intro f
    change ‖weighted x n f‖ ≤ weightBound n * ‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [weighted_ae x n f] with p hp
    rw [hp,norm_mul]
    exact mul_le_mul_of_nonneg_right (poleWeight_bound x n p) (norm_nonneg _))

theorem weightOp_read (x : ℝ) (n : ℕ) (f : Conv.Space) :
    weightOp x n f =ᵐ[volume] fun p => poleWeight x n p * f p :=
  weighted_ae x n f

theorem weightOp_atom (x : ℝ) (n : ℕ) {s : ℝ≥0} (hs : s ≤ 1) (y : ℝ)
    {f : Conv.Space} (hf : f =ᵐ[volume] fun p => if (s:ℝ) < p.1 ∧ p.1 < ((1:ℝ≥0):ℝ)
      then heatKernel (p.1-s) (y-p.2) else 0) :
    ‖weightOp x n f‖ₑ ≤ bridgeCost ^ (1/(2:ℝ)) *
      ‖heatKernel (1-(s:ℝ)) (x-y)‖ₑ := by
  have hm : (∫⁻ p, ‖(weightOp x n f) p‖ₑ ^ (2:ℕ)) ≤
      ∫⁻ p, ENNReal.ofReal (bridge x s y p ^ 2) := by
    apply lintegral_mono_ae
    filter_upwards [weightOp_read x n f,hf] with p ha hb
    rw [ha,hb,poleWeight]
    split_ifs
    · rw [show y-p.2 = -(p.2-y) by ring,heatKernel_neg,
        Real.eNorm_eq_ofReal (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)),
        ← ENNReal.ofReal_pow (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
      exact le_rfl
    all_goals simp
  have hl := hm.trans (bridge_energy x s.coe_nonneg (by exact_mod_cast hs) y)
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (by norm_num) (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  refine (ENNReal.rpow_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_pow (heatKernel_nonneg _ _),← ENNReal.rpow_two,
    ← ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num, ENNReal.rpow_one,
    Real.eNorm_eq_ofReal (heatKernel_nonneg _ _),mul_comm]

variable {Ω : Type*} {α γ x : ℝ} {u : Paths.Field Ω}

def unitInput (α γ x : ℝ) (u : Paths.Field Ω) (n : ℕ)
    (s : ℝ≥0) (w : Ω) (y : ℝ) : Conv.Space :=
  stopField (fun z => (cap α 0 (pole 1 x γ u) n z : WithTop ℝ≥0))
    (fun _ _ _ => (1:ℝ)) s w y • weightOp x n (Conv.integrand 1 γ u s w y)

def inputConst (α : ℝ) := (bridgeCost ^ (1/(2:ℝ))) ^ α

theorem inputConst_finite (ha : 0 < α) : inputConst α ≠ ∞ :=
  (ENNReal.rpow_lt_top_of_nonneg ha.le
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) bridgeCost_finite).ne).ne

theorem unitInput_norm (α γ x : ℝ) (u : Paths.Field Ω) (n : ℕ) {s : ℝ≥0}
    (hs : s ≤ 1) (w : Ω) (y : ℝ) :
    ‖unitInput α γ x u n s w y‖ₑ ≤
      bridgeCost ^ (1/(2:ℝ)) * ‖Unified.Local17.Backward.stopped α 0 (pole 1 x γ u) n s w y‖ₑ := by
  unfold unitInput Unified.Local17.Backward.stopped stopField
  split_ifs
  · rw [one_smul,Conv.integrand,map_smul,eNorm_smul,pole,NNReal.coe_one,eNorm_mul]
    refine (mul_le_mul_right (weightOp_atom x n hs y (Conv.atom_ae 1 s y)) _).trans_eq ?_
    rw [mul_left_comm,mul_comm ‖(u s w y : ℝ)^γ‖ₑ]
  · simp

theorem unitInput_clock (ha : 0 < α) (γ x : ℝ) (u : Paths.Field Ω) (n : ℕ) (w : Ω) :
    clock α 0 1 (unitInput α γ x u n) w ≤
      inputConst α * Unified.Local17.Backward.budget α 0 (pole 1 x γ u) n w := by
  have hc := inputConst_finite ha
  rw [Unified.Local17.Backward.budget,clock,clock,← lintegral_const_mul' _ _ hc]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  have ht : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro y
  exact (ENNReal.rpow_le_rpow (unitInput_norm α γ x u n ht w y) ha.le).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ ha.le)

theorem unitInput_finite (ha : 0 < α) (γ x : ℝ) (u : Paths.Field Ω) (n : ℕ) (w : Ω) :
    clock α 0 1 (unitInput α γ x u n) w ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (inputConst_finite ha)
    (ne_top_of_le_ne_top (by finiteness : (n:ℝ≥0∞) ≠ ∞) (budget_le ha 0 (pole 1 x γ u) n w)))
    (unitInput_clock ha γ x u n w)

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous]

theorem unitInput_pred (hu : Paths.PredictableField F.predictable u)
    (α γ x : ℝ) (n : ℕ) : Pred F (unitInput α γ x u n) := by
  have hp : SheTheorem.PredictableField F (pole 1 x γ u) := pole_pred hu 1 x γ
  have hs := cap_stop hp α 0 n
  have h1 : SheTheorem.PredictableField F (fun _ _ _ => (1:ℝ)) := measurable_const
  have hw : Pred F (fun s w y => weightOp x n (Conv.integrand 1 γ u s w y)) :=
    (Conv.integrand_pred hu 1 γ).comp (f := weightOp x n) (weightOp x n).continuous.measurable
  exact Measurable.smul (h1.stopField hs) hw

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem white_output (W : WhiteNoise P F) (hu : Paths.PredictableField F.predictable u)
    (γ x : ℝ) :
    ∃ Y : ℕ → ℝ≥0 → Ω → Conv.Space, ∀ n,
      Walsh W Conv.basis (unitInput_pred hu 2 γ x n)
        (ae_of_all P (unitInput_finite (by norm_num) γ x u n)) (Y n) := by
  exact Classical.axiomOfChoice fun n =>
    walsh_exists Conv.basis W (unitInput_pred hu 2 γ x n)
      (ae_of_all P (unitInput_finite (by norm_num) γ x u n))

theorem jump_output {a : Index} {S : Set Point} (R : MarkedPRM a P F)
    (hS : MeasurableSet S) (hu : Paths.PredictableField F.predictable u) (γ x : ℝ) :
    ∃ Y : ℕ → ℝ≥0 → Ω → Conv.Space, ∀ n,
      Jump Conv.basis R (unitInput a.val γ x u n) 0 1 S (Y n) := by
  exact Classical.axiomOfChoice fun n =>
    Tail.jump_exists Conv.basis R (unitInput_pred hu a.val γ x n) hS
      (ae_of_all P (unitInput_finite (zero_lt_one.trans a.property.1) γ x u n))

end Group13.Absorbing

#check Group13.Absorbing.weightOp
#check Group13.Absorbing.unitInput_clock
#check Group13.Absorbing.white_output
#check Group13.Absorbing.jump_output
#print axioms Group13.Absorbing.bridge_energy
#print axioms Group13.Absorbing.weightOp_atom
#print axioms Group13.Absorbing.unitInput_pred
#print axioms Group13.Absorbing.unitInput_clock
#print axioms Group13.Absorbing.white_output
#print axioms Group13.Absorbing.jump_output

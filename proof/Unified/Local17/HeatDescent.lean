import Unified.Local17.KernelDeviation
import Unified.Local17.KernelProjection
import Unified.Local17.TraceRegular
/- Replay of 24c8b2aa HeatDescent and InverseHeat for Physical.heatProjection. -/

/- Descend across bands on the original filtration. The kernel acts on
the terminal deficit, a deterministic test of a single future state. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {a : Index}
    {h k γ C z : ℝ} {t T : ℝ≥0}

noncomputable def devTransition (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (k γ C : ℝ) : Prop :=
  ∀ d : ℝ≥0, ∃ K : Kernel FM FM, IsMarkovKernel K ∧ Shift.Transition P F X d K ∧
    ∀ ν, deviation (K ν) ν d k γ C

omit [IsProbabilityMeasure P] in
theorem readProjection (mean : Physical.heatProjection P F X) (ht : (T:ℝ) < h)
    (lt : t < T) (k x : ℝ) :
    let Y := fun w => heatRead h k (h-T) x (X T w)
    Integrable Y P ∧ P[Y | F t] =ᵐ[P] fun w => heatRead h k (h-t) x (X t w) := by
  obtain ⟨i,e⟩ := mean t ((T:ℝ)-t) (h-T) x (NNReal.coe_nonneg _)
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr lt)) (sub_pos.mpr ht)
  rw [add_sub_cancel,Real.toNNReal_coe] at i e
  rw [Real.toNNReal_coe,show (T:ℝ)-t+(h-T)=h-t by ring] at e
  exact ⟨i.const_mul _,(condExp_smul (h^(-k))
    (fun w => HeatStart.evolve (X T w) (h-T) x) (F t)).trans
    (e.mono fun w hw => congrArg (h^(-k) * ·) hw)⟩

theorem heatBandMeans {H : ℝ≥0 → Ω → ℝ} {x : ℝ}
    (ad : Adapted F X) (mean : Physical.heatProjection P F X)
    (tr : devTransition P F X k γ C) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (pole : (T:ℝ) < h)
    (eq : ∀ s ≤ T, H s =ᵐ[P] fun w => heatRead h k (h-s) x (X s w)) (z : ℝ) :
    bandMeans P F H (fun w => heatRead h k (h-T) x (X T w)) T z (C*(1+z^γ)) := by
  intro t ht l u hl hu E me sub
  obtain ⟨iy,cy⟩ := readProjection mean pole ht k x
  have he := eq t ht.le
  constructor
  · let d := T-t
    let f (ν : FM) := max (l-heatRead h k (h-T) x ν) 0
    have mf : Measurable f :=
      (measurable_const.sub (heatReadMeas (sub_pos.mpr pole) h k x)).max measurable_const
    have int : Integrable (fun w => f (X T w)) P :=
      ((integrable_const _).sub iy).sup (integrable_const _)
    have td : t+d = T := add_tsub_cancel_of_le ht.le
    obtain ⟨K,mk,tk,dev⟩ := tr d
    have cp := kernelProjection (s:=t) ad tk mf (by rw [td]; exact int)
    rw [td] at cp
    rw [mul_comm (P.real E)]
    apply testUpper int me
    filter_upwards [cp,he] with w cw ew
    intro hw
    rw [cw]
    obtain ⟨lo,up⟩ := sub w hw
    rw [ew] at lo up
    have de : (d:ℝ) = (T:ℝ) - t := NNReal.coe_sub ht.le
    obtain ⟨id,bd⟩ := dev (X t w) (h-t) h x (by rw [de]; linarith)
      (sub_le_self _ (NNReal.coe_nonneg _))
    rw [show h-(t:ℝ)-d = h-T by rw [de]; ring] at id bd
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) id
      (ae_of_all _ fun ν => max_le ?_ (abs_nonneg _))) (bd.trans ?_)
    · linarith [neg_le_abs (heatRead h k (h-T) x ν - heatRead h k (h-t) x (X t w))]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow (hl.trans lo).le (up.le.trans hu) hg)) hc
  · rw [mul_comm (P.real E)]
    apply testUpper iy me
    filter_upwards [cy,he] with w hw ew
    intro hw'
    rw [hw,← ew]
    exact (sub w hw').2.le

theorem heatDescent {x : ℝ}
    (ad : Adapted F X) (mean : Physical.heatProjection P F X) (tr : devTransition P F X k γ C)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (pt : 0 < T) (pole : (T:ℝ) < h)
    (ht : heatTrace P F μ X h k x T) (hz : 0 < heatRead h k h x μ) (n : ℕ) :
    let z := heatRead h k h x μ
    P.real {w | heatRead h k (h-T) x (X T w) ≤ z/2} ≤
      (C*(1+z^γ)/(z/(4*((n:ℝ)+1))))^n := by
  obtain ⟨H,ha,reg,eq⟩ := ht
  refine bandDescent ha (readProjection mean pole pt k x).1 ?_
    (heatBandMeans ad mean tr hc hg pole eq _) (by positivity) hz n
  filter_upwards [reg,eq T le_rfl] with w hw he
  exact ⟨hw.1,hw.2.1,hw.2.2.ge,he.le⟩

variable {n : ℕ}

theorem enoughBands (hg : γ < 1) : ∃ n : ℕ, (32:ℝ) ≤ (n:ℝ)*(1-γ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (32/(1-γ))
  exact ⟨n,(div_le_iff₀ (by linarith : 0 < 1-γ)).mp hn⟩

theorem descentOrder (hz : 1 ≤ z) (hc : 0 ≤ C) (hg : 0 ≤ γ)
    (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ)) :
    (C*(1+z^γ)/(z/(4*((n:ℝ)+1))))^n ≤
      (8*((n:ℝ)+1)*C)^n * ((1+z)/2)^(-32:ℝ) := by
  have pz := zero_lt_one.trans_le hz
  have e : C*(1+z^γ)/(z/(4*((n:ℝ)+1))) ≤ 8*((n:ℝ)+1)*C*z^(γ-1) := by
    rw [Real.rpow_sub_one pz.ne']
    have b : 1+z^γ ≤ 2*z^γ := by linarith [Real.one_le_rpow hz hg]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b hc)
      (by positivity : 0 ≤ z/(4*((n:ℝ)+1)))).trans_eq ?_
    field_simp
    ring
  refine (pow_le_pow_left₀ (by positivity) e n).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast pz.le]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hz (show (γ-1)*n ≤ -32 by nlinarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))) (by positivity)

end Unified.Local17.Bands

#check Unified.Local17.Bands.devTransition
#print axioms Unified.Local17.Bands.devTransition
#check Unified.Local17.Bands.readProjection
#print axioms Unified.Local17.Bands.readProjection
#check Unified.Local17.Bands.heatBandMeans
#print axioms Unified.Local17.Bands.heatBandMeans
#check Unified.Local17.Bands.heatDescent
#print axioms Unified.Local17.Bands.heatDescent
#check Unified.Local17.Bands.enoughBands
#print axioms Unified.Local17.Bands.enoughBands
#check Unified.Local17.Bands.descentOrder
#print axioms Unified.Local17.Bands.descentOrder

import Unified.DotTakeover.HeatAdapterC1
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Gen.Par
open Unified.Theory08
open Unified.Theory09 (gapPair ordinary mixed cuspValue cuspSlope regularSlot regularHeat pairRead squarePair)
set_option maxHeartbeats 2500000
variable (P : Gen.Par)

theorem heat_weight_first_C (h x y : ℝ) :
    deriv (P.weight h x) y = P.weight h x y * ((x-y)/h) := by
  have e : P.weight h x = P.gaussY h x 1 := by funext y; simp [Gen.Par.weight,gaussY,cap]
  rw [e,(P.gy1 h x 1 y).deriv,one_mul]

theorem heat_weight_second_C (h x y : ℝ) (hh : 0 < h) :
    deriv (deriv (P.weight h x)) y = P.weight h x y * (((x-y)/h)^2-1/h) := by
  have e : P.weight h x = P.gaussY h x 1 := by funext y; simp [Gen.Par.weight,gaussY,cap]
  rw [e,P.gy2 hh,← e,P.coord_sq hh]
  have hc := P.cp
  field_simp

def regularKernelC (h x b y z : ℝ) :=
  gapPair (ordinary (P.weight h x) b (119/100)) b (cuspValue (119/100)) y z +
  gapPair (mixed (P.weight h x) b) b (cuspSlope (119/100)) y z

theorem regularKernel_sign_C (h x b y z : ℝ) :
    P.regularKernelC h x (-b) y z = P.regularKernelC h x b y z := by
  unfold regularKernelC gapPair ordinary mixed cuspValue cuspSlope
  simp only [neg_sq,neg_mul,abs_neg, div_neg]
  ring

theorem regularKernel_sum_C (h x y z : ℝ) (hh : 0 < h) :
    P.regularKernelC h x (√(P.c/h)) y z + P.regularKernelC h x (√(P.c/h)) z y =
      P.smoothLap h x (y,z) := by
  have hc := P.cp
  have hd : 0 < √(P.c/h) := by positivity
  let d := √(P.c/h)
  have hd' : 0 < d := hd
  have hd2 : d^2 = P.c/h := Real.sq_sqrt (by positivity)
  change P.regularKernelC h x d y z + P.regularKernelC h x d z y = _
  have e1 : P.coordT h x y - P.coordT h x z = d*(y-z) := by unfold coordT d; ring
  have e2 : d*(z-y) = -(d*(y-z)) := by ring
  unfold regularKernelC gapPair ordinary mixed cuspValue cuspSlope smoothLap width
  simp only [P.heat_weight_first_C, P.heat_weight_second_C h x _ hh,
    Unified.Theory08.K, e1, e2, abs_neg, div_neg, hd2, P.coord_sq hh]
  by_cases hyz : y = z
  · subst z
    simp only [sub_self,mul_zero,abs_zero,neg_zero,zero_mul,Real.exp_zero,div_zero]
    field_simp
    ring
  · have hr : d*(y-z) ≠ 0 := mul_ne_zero hd'.ne' (sub_ne_zero.mpr hyz)
    field_simp [hh.ne',hc.ne',hd'.ne',sub_ne_zero.mpr hyz,hr]
    ring

theorem regularKernel_integrable_C (h x b : ℝ) (hh : 0 < h) (ν : FiniteMeasure ℝ) :
    Integrable (fun p : ℝ × ℝ => P.regularKernelC h x b p.1 p.2)
      ((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
  obtain ⟨_,_,_,_,ho,hm⟩ := Unified.Theory09.jet_bounds hh P.k x b (119/100)
  have hw := P.heat_weight_adapter_C h x hh
  have hv (r : ℝ) : |cuspValue (119/100) r| ≤ 1 := by
    rw [cuspValue,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)
  have hg (r : ℝ) : |cuspSlope (119/100) r| ≤ (119/100:ℝ) := by
    by_cases hr : r = 0
    · norm_num [cuspSlope,hr]
    rw [cuspSlope,abs_div,div_le_iff₀ (abs_pos.mpr hr),abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (by norm_num : 0 ≤ (119/100:ℝ)),abs_abs]
    exact mul_le_of_le_one_right (by positivity) (hv r)
  unfold regularKernelC
  rw [hw]
  exact ((Unified.Theory09.gap_bounded ho b (by unfold cuspValue; fun_prop) hv).integrable ν).add
    ((Unified.Theory09.gap_bounded hm b (by unfold cuspSlope; fun_prop) hg).integrable ν)

theorem regularSlot_integral_C (h x b : ℝ) (hh : 0 < h) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (v : Ω × ℝ) :
    regularSlot X (Unified.Theory09.weight h P.k x) b (119/100) v =
      ∫ p, P.regularKernelC h x b p.1 p.2
        ∂((Unified.Theory09.preState X v : Measure ℝ).prod (Unified.Theory09.preState X v : Measure ℝ)) := by
  let ν := Unified.Theory09.preState X v
  obtain ⟨_,_,_,_,ho,hm⟩ := Unified.Theory09.jet_bounds hh P.k x b (119/100)
  have hv (r : ℝ) : |cuspValue (119/100) r| ≤ 1 := by
    rw [cuspValue,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)
  have hg (r : ℝ) : |cuspSlope (119/100) r| ≤ (119/100:ℝ) := by
    by_cases hr : r = 0
    · norm_num [cuspSlope,hr]
    rw [cuspSlope,abs_div,div_le_iff₀ (abs_pos.mpr hr),abs_mul,abs_mul,abs_neg,
      abs_of_nonneg (by norm_num : 0 ≤ (119/100:ℝ)),abs_abs]
    exact mul_le_of_le_one_right (by positivity) (hv r)
  unfold regularSlot pairRead squarePair regularKernelC
  rw [P.heat_weight_adapter_C h x hh]
  exact (integral_add ((Unified.Theory09.gap_bounded ho b (by unfold cuspValue; fun_prop) hv).integrable ν)
    ((Unified.Theory09.gap_bounded hm b (by unfold cuspSlope; fun_prop) hg).integrable ν)).symm

theorem regularHeat_integral_C (h x : ℝ) (hh : 0 < h) {Ω : Type*}
    (X : Unified.Paths.Process Ω) (v : Ω × ℝ) :
    regularHeat X h P.k x (√(P.c/h)) (119/100) v =
      (∫ p, P.smoothLap h x p
        ∂((Unified.Theory09.preState X v : Measure ℝ).prod (Unified.Theory09.preState X v : Measure ℝ))) / 2 := by
  let ν := Unified.Theory09.preState X v
  let d := √(P.c/h)
  let R := fun p : ℝ × ℝ => P.regularKernelC h x d p.1 p.2
  let R' := fun p : ℝ × ℝ => P.regularKernelC h x d p.2 p.1
  have i := P.regularKernel_integrable_C h x d hh ν
  have j : Integrable R' ((ν : Measure ℝ).prod (ν : Measure ℝ)) := by
    exact (Measure.measurePreserving_swap (μ := (ν : Measure ℝ)) (ν := (ν : Measure ℝ))).integrable_comp_of_integrable i
  have e : (∫ p, R' p ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) =
     ∫ p, R p ∂((ν : Measure ℝ).prod (ν : Measure ℝ)) := integral_prod_swap R
  have eqK : (fun p : ℝ × ℝ => P.smoothLap h x p) = fun p => R p + R' p := by
    funext p
    exact (P.regularKernel_sum_C h x p.1 p.2 hh).symm
  unfold regularHeat
  rw [P.regularSlot_integral_C h x d hh, P.regularSlot_integral_C h x (-d) hh]
  simp_rw [P.regularKernel_sign_C]
  change (1/2:ℝ) * ((∫ p, R p ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) +
    ∫ p, R p ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) = _
  rw [eqK, integral_add i j, e]
  ring

#print axioms heat_weight_first_C
#print axioms heat_weight_second_C
#print axioms regularKernel_sign_C
#print axioms regularKernel_sum_C
#print axioms regularKernel_integrable_C
#print axioms regularSlot_integral_C
#print axioms regularHeat_integral_C
end Gen.Par

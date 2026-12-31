import L13Slab

/- Conditional isometry of the finite coordinate increments.
   Conditioning is stated as equality of integrals over arbitrary
   F_s events so no regular conditional probability is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 650000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0} {A : Set Ω}

def masked (i : Fin R.width) (s t : ℝ≥0) (A : Set Ω) : ℝ × Ω × ℝ → ℝ :=
  {p | p.2.1 ∈ A}.indicator (zeroExtendField (slab R i s t))

lemma masked_value (i : Fin R.width) (s t : ℝ≥0) (A : Set Ω) (r : ℝ) (ω : Ω) (y : ℝ) :
    masked R i s t A (r,ω,y) =
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => A.indicator (fun _ => R.e i y) ω) r := by
  by_cases h : ω ∈ A <;> by_cases k : r ∈ Ioc (s:ℝ) (t:ℝ) <;>
    simp only [masked,indicator,mem_ofPred_eq,slab,window_ext,h,k] <;> split_ifs <;> rfl

lemma masked_inner [SFinite P] (i j : Fin R.width) (ha : MeasurableSet A)
    (hi : MemLp (masked R i s t A) 2 (volume.prod (P.prod volume)))
    (hj : MemLp (masked R j s t A) 2 (volume.prod (P.prod volume))) :
    (∫ p, masked R i s t A p * masked R j s t A p ∂(volume.prod (P.prod volume))) =
      volume.real (Ioc (s:ℝ) (t:ℝ)) * (P.real A * (if i = j then (1:ℝ) else 0)) := by
  have hm : Integrable (fun p => masked R i s t A p * masked R j s t A p)
      (volume.prod (P.prod volume)) := hi.integrable_mul hj
  rw [integral_prod _ hm]
  let c := if i = j then (1:ℝ) else 0
  let B := Ioc (s:ℝ) (t:ℝ)
  have he : (∫ r, B.indicator (fun _ => P.real A * c) r) = volume.real B * (P.real A * c) := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hm.prod_right_ae] with r hr
  rw [integral_prod _ hr]
  unfold B
  by_cases h : r ∈ Ioc (s:ℝ) (t:ℝ)
  · rw [indicator_of_mem h]
    have he' : (∫ ω, A.indicator (fun _ => c) ω ∂P) = P.real A * c := by
      rw [integral_indicator ha,setIntegral_const,smul_eq_mul]
    refine Eq.trans (integral_congr_ae ?_) he'
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · simp only [masked_value,indicator_of_mem h,indicator_of_mem hω]
      exact orthogonal R i j
    simp only [masked_value,indicator_of_mem h,indicator_of_notMem hω,mul_zero,integral_zero]
  simp only [masked_value,indicator_of_notMem h,mul_zero,integral_zero]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

theorem conditional_covariance (i j : Fin R.width) (hst : s ≤ t)
    (ha : MeasurableSet[F s] A) :
    (∫ ω in A, inc R W i s t ω * inc R W j s t ω ∂P) =
      ((t:ℝ)-s) * (P.real A * (if i = j then (1:ℝ) else 0)) := by
  obtain ⟨x,hx,hy⟩ := event_read R W i hst ha
  obtain ⟨u,hu,hv⟩ := event_read R W j hst ha
  have ha' : MeasurableSet A := F.le s A ha
  have hh : ⟪closureIntegral W x,closureIntegral W u⟫ = ⟪x.val,u.val⟫ :=
    (closureIntegral W).inner_map_map x u
  rw [L2.inner_def,L2.inner_def] at hh
  have he := masked_inner R (s:=s) (t:=t) i j ha' ((Lp.memLp x.val).ae_eq hx)
    ((Lp.memLp u.val).ae_eq hu)
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at he
  rw [← integral_indicator ha']
  refine Eq.trans (integral_congr_ae ?_) (hh.trans ((integral_congr_ae ?_).trans he))
  · filter_upwards [hy,hv] with ω hy' hv'
    rw [Real.inner_apply,hy',hv']
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]
    simp only [indicator_of_notMem hω,mul_zero]
  filter_upwards [hx,hu] with p hx' hu'
  rw [Real.inner_apply,hx',hu']
  rfl

theorem isometry (i : Fin R.width) (hst : s ≤ t) :
    (∫ ω, inc R W i s t ω ^ 2 ∂P) = (t:ℝ) - s := by
  simpa [sq] using conditional_covariance R W i i hst (A:=univ) MeasurableSet.univ

end OrderChain.Coordinate
#check OrderChain.Coordinate.conditional_covariance
#print axioms OrderChain.Coordinate.conditional_covariance
#print axioms OrderChain.Coordinate.isometry

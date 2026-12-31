import L13Refine

/- The input of an elementary integral is represented in the genuine
   L²(time, L²(P,H)) norm. This norm is defined without a separability
   assumption on the underlying probability space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Refinement
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 700000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   {R : Frame} {s t : ℝ≥0}

abbrev Time (P : Measure Ω) := Lp (Random P) 2 (volume : Measure ℝ)

def slab (s t : ℝ≥0) (v : Random P) : Time P :=
  indicatorConstLp 2 (measurableSet_Ioc (a:=(s:ℝ)) (b:=(t:ℝ))) measure_Ioc_lt_top.ne v

lemma slab_ae (s t : ℝ≥0) (v : Random P) :
    ⇑(slab s t v) =ᵐ[volume] (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => v) :=
  indicatorConstLp_coeFn

lemma slab_norm (h : s ≤ t) (v : Random P) :
    ‖slab s t v‖ ^ 2 = ((t:ℝ)-s) * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have e : (∫ r : ℝ, (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => ‖v‖ ^ 2) r) =
      ((t:ℝ)-s) * ‖v‖ ^ 2 := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),smul_eq_mul]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [slab_ae s t v] with r hr
  by_cases k : r ∈ Ioc (s:ℝ) (t:ℝ)
  · rw [hr,indicator_of_mem k,indicator_of_mem k,real_inner_self_eq_norm_sq]
  rw [hr,indicator_of_notMem k,indicator_of_notMem k,inner_zero_right]

lemma disjoint {a b : ℝ≥0} (h : t ≤ a) (v w : Random P) :
    ⟪slab s t v,slab a b w⟫ = 0 := by
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_) (integral_zero _ _)
  filter_upwards [slab_ae s t v,slab_ae a b w] with r hr hu
  by_cases k : r ∈ Ioc (s:ℝ) (t:ℝ)
  · have kn : r ∉ Ioc (a:ℝ) (b:ℝ) := fun hr' =>
      not_lt_of_ge (k.2.trans (NNReal.coe_le_coe.mpr h)) hr'.1
    rw [hu,indicator_of_notMem kn,inner_zero_right]
  rw [hr,indicator_of_notMem k,inner_zero_left]

variable (d : Sample R P F s t)

def input (i : Fin R.width) : Time P :=
  ∑ j ∈ Finset.range d.N, slab (d.time j) (d.time (j+1)) ((d.mem j i).toLp _)

lemma input_norm (i : Fin R.width) : ‖input d i‖ ^ 2 =
    ∑ j ∈ Finset.range d.N, ((d.time (j+1):ℝ)-d.time j) * ‖(d.mem j i).toLp _‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,input,sum_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_sum,Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq,slab_norm (step d j)]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [real_inner_comm]
      exact disjoint (d.mono h) _ _
    exact disjoint (d.mono h) _ _
  exact fun hj' => (hj' hj).elim

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem equality (W : SheTheorem.WhiteNoise P F) :
    ‖value d W‖ ^ 2 = ∑ i, ‖input d i‖ ^ 2 := by
  rw [isometry,energy]
  simp_rw [input_norm,Finset.mul_sum]
  exact Finset.sum_comm

end OrderChain.Refinement
#check OrderChain.Refinement.equality
#print axioms OrderChain.Refinement.equality

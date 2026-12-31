import G19Guards
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Shift
variable {D B : MarkedPRM a P F} {E : Set (Ω × Point)}

open Classical
variable {ι : Type*} [Fintype ι] {M : Ω → Measure Point}

variable {V : ι → Window a} {C : Window a} {T : Set (Counts ι)} {S : Set Ω}
    {t : ℝ≥0} {Y Z : Ω → Counts ι}

def CloseLaw (P : Measure Ω) (S : Set Ω) (Y Z : Ω → Counts ι) (ε : ℝ) : Prop :=
  ∀ T : Set (Counts ι), MeasurableSet T → |hitLaw P S Y T - hitLaw P S Z T| ≤ ε

theorem approx_step [F.IsComplete P] (p : Paid P F a M)
    (pair : markedPair D B) (g : Guards r s C V) (ht : ∀ i, ∀ q ∈ (V i).carrier, t < q.1)
    (dom : ∀ w, M w (⋃ i, (V i).carrier) ≤ D.N w C.carrier + B.N w C.carrier)
    (hS : MeasurableSet[F t] S) (hY : Measurable[F t] Y) (hT : MeasurableSet T) :
    |hitLaw P S (Y + tally M V) T - evolveLaw (hitLaw P S Y) V T| ≤
      16 * ((intensity a).real C.carrier)^2 := by
  obtain ⟨is,es⟩ := step_payment p V ht hS hY hT
  obtain ⟨ic,ec⟩ := overrun_bound pair C
  have iy := flag_int ((hY.mono (F.le t) le_rfl).add (p.tally_meas V)) hT P
  rw [← es,hitLaw,← integral_sub iy.integrableOn is.integrableOn,← Real.norm_eq_abs]
  have ib := ic.const_mul 4
  apply le_trans (b:=∫ w in S, 4 * overrun D B C w ∂P)
  · apply norm_integral_le_of_norm_le ib.integrableOn
    apply ae_restrict_of_ae
    filter_upwards [p.unit,ae_all_iff.mpr (fun i => p.finite (V i)),D.version C,B.version C]
      with w hw hv hd hb
    rw [Real.norm_eq_abs]
    apply test_error
    · intro i
      by_cases z : M w (V i).carrier = 0
      · exact Or.inl (by simp [tally,measureReal_def,z])
      exact Or.inr (by simpa [tally,measureReal_def] using ENNReal.toReal_mono (hv i) (hw _ z))
    · have h := dom w
      rw [hd,hb,← Nat.cast_add] at h
      have e := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
      simp only [tally,← measureReal_iUnion_fintype (μ:=M w) (f:=fun i => (V i).carrier)
        g.disjoint (fun i => (V i).measurable) hv]
      simpa only [arrivals,measureReal_def,ENNReal.toReal_natCast] using e
  · refine (setIntegral_le_integral ib (ae_of_all _ fun w =>
      mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (overrun_pos ..))).trans ?_
    rw [integral_const_mul]
    linarith

theorem evolve_contraction {ε : ℝ} (h : CloseLaw P S Y Z ε)
    (hc : ∑ i, (intensity a).real (V i).carrier ≤ 1) (hT : MeasurableSet T) :
    |evolveLaw (hitLaw P S Y) V T - evolveLaw (hitLaw P S Z) V T| ≤ ε := by
  let d := fun U => hitLaw P S Y U - hitLaw P S Z U
  let x := fun i => (intensity a).real (V i).carrier
  have e : evolveLaw (hitLaw P S Y) V T - evolveLaw (hitLaw P S Z) V T =
      d T * (1-∑ i, x i) + ∑ i, d (shiftTest T i) * x i := by
    unfold evolveLaw d x
    rw [add_sub_add_comm,← Finset.sum_sub_distrib,mul_sub,mul_one,Finset.mul_sum]
    conv_rhs => rw [sub_add_eq_add_sub,add_sub_assoc,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  have h₁ : |d T * (1-∑ i, x i)| ≤ ε*(1-∑ i, x i) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hc)]
    exact mul_le_mul_of_nonneg_right (h T hT) (sub_nonneg.mpr hc)
  have h₂ : |∑ i, d (shiftTest T i) * x i| ≤ ε*(∑ i, x i) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    have hn : 0 ≤ x i := measureReal_nonneg
    rw [abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (h _ (shift_meas hT i)) hn
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.CloseLaw
#print axioms SHEUnified.Group19.Triangle.CloseLaw
#check @SHEUnified.Group19.Triangle.approx_step
#print axioms SHEUnified.Group19.Triangle.approx_step
#check @SHEUnified.Group19.Triangle.evolve_contraction
#print axioms SHEUnified.Group19.Triangle.evolve_contraction


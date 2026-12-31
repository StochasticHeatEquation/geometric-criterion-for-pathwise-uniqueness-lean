import Unified.Local17.DriverUnit

/-! Exact downward deviation event at physical time 1-b. It is the
centered driver integral crossing -Z/2, with √2 only on white noise. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

def down (K : Law) (b : ℝ) (μ : FM) :=
  (K (1-b).toNNReal μ).real {ν | moment ν b ≤ moment μ 1/2}

omit [IsProbabilityMeasure P] in
theorem down_event {K : Law} {J : Ω → ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (mX : Measurable (X (1-b).toNNReal))
    (law : P.map (X (1-b).toNNReal) = K (1-b).toNNReal μ)
    (eq : ∀ᵐ ω ∂P, HeatStart.evolve (X (1-b).toNNReal ω) b 0 =
      HeatStart.evolve μ 1 0 + J ω) :
    down K b μ = P.real {ω | J ω ≤ -(moment μ 1)/2} := by
  rw [down,← law,map_measureReal_apply mX
    (measurableSet_le (moment_meas hb.1) measurable_const)]
  apply measureReal_congr
  filter_upwards [eq] with ω e
  simp only [centered] at e
  change moment (X (1-b).toNNReal ω) b ≤ moment μ 1/2 ↔ J ω ≤ -(moment μ 1)/2
  rw [e]
  constructor <;> intro h <;> linarith

theorem white_down (sol : Gaussian.Solution W γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) :
    let T := (1-b).toNNReal
    let H := Gaussian.integrand γ u (Mild.onTime T (MildKernel.φ 1 0))
    ∃ (h : PredictableField F H) (l : LocallySquareIntegrable P H),
      down (Shift.whiteKernel.{v} sol.admissible) b μ =
        P.real {ω | Real.sqrt 2 * localIntegral W h l T ω ≤ -(moment μ 1)/2} := by
  let T := (1-b).toNNReal
  have ht : (T:ℝ) < 1 := by
    unfold T
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le)]
    linarith [hb.1]
  obtain ⟨h,l,r⟩ := sol.smoothed T ht 0
  have e : 1-(T:ℝ) = b := by
    unfold T
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_sub_cancel]
  rw [e] at r
  exact ⟨h,l,down_event (X := X) (J := fun ω => Real.sqrt 2 * localIntegral W h l T ω)
    hb sol.paths.adapted.measurable (Shift.white_from_state (Shift.white_start_iff.mp sol).2 _) r⟩

theorem jump_down (sol : Stable.LocalSolution D γ μ X u) (hb : b ∈ Ioo (0:ℝ) 1) :
    let T := (1-b).toNNReal
    ∃ I, Stable.Compensated D (Stable.timeMarkField γ u (Mild.onTime T (MildKernel.φ 1 0))) I ∧
      down (Shift.jumpKernel.{v} (b:=a) sol.admissible) b μ =
        P.real {ω | I T ω ≤ -(moment μ 1)/2} := by
  let T := (1-b).toNNReal
  have ht : (T:ℝ) < 1 := by
    unfold T
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le)]
    linarith [hb.1]
  obtain ⟨I,h,r⟩ := sol.smoothed T ht 0
  have e : 1-(T:ℝ) = b := by
    unfold T
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hb.2.le),sub_sub_cancel]
  rw [e] at r
  exact ⟨I,h,down_event (X := X) (J := I T) hb sol.paths.adapted.measurable
    (Shift.jump_from_state (Shift.jump_start_iff.mp sol).2 _) r⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.down
#print axioms Unified.Local17.Physical.down
#check Unified.Local17.Physical.down_event
#print axioms Unified.Local17.Physical.down_event
#check Unified.Local17.Physical.white_down
#print axioms Unified.Local17.Physical.white_down
#check Unified.Local17.Physical.jump_down
#print axioms Unified.Local17.Physical.jump_down

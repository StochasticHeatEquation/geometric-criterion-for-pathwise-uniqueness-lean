import Unified.Theory14.WeakBoundaryHitScaling

/-! The upper bound only uses upper spectral estimates. Integrability
of the wider weight follows from the backward heat projection. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set SheTheorem CriticalGeometry
open scoped NNReal ENNReal Topology
namespace Unified.Theory14

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {K : Local17.Physical.Law} {α γ k T ρ A D : ℝ}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem canonicalBoundary_meas (ad : Adapted F X) (T a b : ℝ) :
    MeasurableSet {w | (canonicalBoundary X T w ∩ Ioo a b).Nonempty} := by
  let x := (a+b)/2
  let r := (b-a)/2
  have e : {w | (canonicalBoundary X T w ∩ Ioo a b).Nonempty} =
      X T.toNNReal ⁻¹' detects x r := by
    unfold detects
    rw [show x-r = a by unfold x r; ring,show x+r = b by unfold x r; ring]
    rfl
  rw [e]
  exact (ad.measurable (i := T.toNNReal)) (detectsMeas x r)

def boundaryCost (μ : FiniteMeasure ℝ) (k T ρ A D : ℝ) :=
  D * (A * startBound μ k T 128 (1/4) / T^ρ)

theorem boundaryCost_nonneg (μ : FiniteMeasure ℝ) (k ρ : ℝ)
    (ht : 0 < T) (ha : 0 ≤ A) (hd : 0 ≤ D) : 0 ≤ boundaryCost μ k T ρ A D := by
  have h : 0 ≤ startBound μ k T 128 (1/4) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) measureReal_nonneg)
      (heatKernel_nonneg _ _)) _
  unfold boundaryCost
  positivity

theorem weak_ball_bound (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (dom : ∀ ν, unitHit K ν ≤ D * wide 128 ν)
    (spec : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K (Local17.Physical.powerIndex α γ) b
        (wide 128) ν ≤ A * b^ρ * wide 128 ν)
    (x r : ℝ) (hr : 0 < r) (le : r ≤ Real.sqrt T) :
    P.real (ballHit (canonicalBoundary X T) x r) ≤
      boundaryCost μ (Local17.Physical.powerIndex α γ) T ρ A D * r^(2*ρ) := by
  let k := Local17.Physical.powerIndex α γ
  obtain ⟨hX,z,_⟩ := sol.data hm ht
  have law := weak_boundary_conditional sol hm ht
  have i := hitIntegrable (G := dyadicInfo F ht) (law.1 x r hr)
  have h : r^2 ≤ T := (pow_le_pow_left₀ hr.le le 2).trans_eq (Real.sq_sqrt ht.le)
  have hh := sq_pos_of_pos hr
  have e := law.2 (r^2) x hh h
  rw [Real.sqrt_sq hr.le] at e
  have iw : Integrable (atZoom (wide 128) X k (r^2) T x) P :=
    weightObservation hX.1.adapted hX.1.initial hX.2.2.2 (by norm_num : (0:ℝ) < 128)
      (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hh k T x
  have mw : Measurable (wide 128) := weightMeas (by norm_num : (0:ℝ) < 128) (1/4)
  have bs : wide 128 (focus T k x μ) ≤ startBound μ k T 128 (1/4) :=
    startPowerBound μ k x ht (by norm_num) (by norm_num)
  rw [← hitIntegral i,← integral_condExp (F.le (T-r^2).toNNReal)]
  refine (integral_mono_ae integrable_condExp (iw.const_mul D)
    (e.mono fun w hw => hw.trans_le (dom _))).trans ?_
  rw [integral_const_mul,boundary_zoom_read hX z mw hh h x]
  have bp := div_pos hh ht
  refine (mul_le_mul_of_nonneg_left ((spec _ bp ((div_le_one ht).mpr h) _).trans
    (mul_le_mul_of_nonneg_left bs (mul_nonneg ha (Real.rpow_nonneg bp.le _)))) hd).trans_eq ?_
  rw [Real.div_rpow hh.le ht.le,Real.rpow_mul hr.le,Real.rpow_two]
  unfold boundaryCost k
  ring

/-- Both the canonical bound and its transfer to all continuous
representatives are on a single event for each fixed T. -/
def BoundaryConclusion (P : Measure Ω) (X : Paths.Process Ω) (μ : FiniteMeasure ℝ)
    (K : Local17.Physical.Law) (k T ρ C : ℝ) : Prop :=
  (∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
    P.real (ballHit (canonicalBoundary X T) x r) =
      unitQ K k (r^2/T) (unitHit K) (focus T k x μ) ∧
    P.real (ballHit (canonicalBoundary X T) x r) ≤ C * r^(2*ρ)) ∧
  ∀ᵐ w ∂P, dimH (canonicalBoundary X T w) ≤ ENNReal.ofReal (1 - 2*ρ) ∧
    ∀ f : ℝ → ℝ≥0, Continuous f → (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
      dimH (frontier {y | (f y : ℝ) = 0}) ≤ ENNReal.ofReal (1 - 2*ρ)

theorem weak_boundary_dimension (sol : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (ht : 0 < T) (hp : 0 < ρ) (hu : ρ < 1/2) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (dom : ∀ ν, unitHit K ν ≤ D * wide 128 ν)
    (spec : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K (Local17.Physical.powerIndex α γ) b
        (wide 128) ν ≤ A * b^ρ * wide 128 ν) :
    BoundaryConclusion P X μ K (Local17.Physical.powerIndex α γ) T ρ
      (boundaryCost μ (Local17.Physical.powerIndex α γ) T ρ A D) := by
  have ad := (sol.data hm ht).1.1.adapted
  have bound := weak_ball_bound sol hm ht ha hd dom spec
  refine ⟨fun x r hr le => ⟨weak_boundary_hit_scaling sol hm ht x r hr le,bound x r hr le⟩,?_⟩
  have du := SHEClosed.dimension_upper P (canonicalBoundary X T) (fun _ => isClosed_frontier)
    (canonicalBoundary_meas ad T) hp hu (Real.sqrt_pos.mpr ht) bound
  filter_upwards [du] with w hw
  refine ⟨hw,fun f hf he => ?_⟩
  have eq : (⇑(Shift.recoveredProfile (X T.toNNReal w))) = f :=
    Paths.density_unique (Shift.recoveredProfile _).continuous hf
      ((Shift.recover_spec (μ := X T.toNNReal w) ⟨f,hf,he⟩).symm.trans he)
  rw [← eq]
  exact hw

end Unified.Theory14

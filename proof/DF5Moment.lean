import UnitWeights
import ScaledDrivers
import Unified.Local17.WeakRealization
import Actual.FullSolution

/-! Only the single quarter-power estimate at D₀=256·402 is consumed.
    The narrower 128 bound follows by comparing the two heat kernels. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


local notation "FM" => FiniteMeasure ℝ
abbrev D₀ : ℝ := 256 * 402

structure OneWidth (K : ℝ≥0 → Kernel FM FM) (k ρ : ℝ) (Φ : FM → ℝ) : Prop where
  positive : 0 < ρ
  upper : ρ < 1/2
  meas : Measurable Φ
  dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν
  eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν, unitQ K k b Φ ν = b^ρ * Φ ν
  cost : ∃ A : ℝ, unitWeight K k ρ D₀ (1/4) A

def Cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (k ρ D : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧ weightInput P X k ρ D a b C

structure Marginal {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (k ρ : ℝ) (Φ : FM → ℝ) : Prop where
  restart : restartInput P F Φ X k ρ
  cost : Cost P X k ρ D₀

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {K : ℝ≥0 → Kernel FM FM} {Φ : FM → ℝ}

def widenFactor := (Real.sqrt D₀ / Real.sqrt 128)^(1/4:ℝ)

theorem narrow_le (ν : FM) : wide 128 ν ≤ widenFactor * wide D₀ ν := by
  have hd : 0 < D₀ := by norm_num [D₀]
  have c : 0 ≤ Real.sqrt D₀ / Real.sqrt 128 := by positivity
  have i : Integrable (heatKernel D₀) (ν : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable ν hd 0
  have e := integral_mono_of_nonneg (μ := (ν : Measure ℝ))
    (f := heatKernel 128) (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul (Real.sqrt D₀ / Real.sqrt 128))
    (ae_of_all _ (kernelCompare (by norm_num : (0:ℝ)<128) (by norm_num [D₀] : (128:ℝ) ≤ D₀)))
  rw [integral_const_mul] at e
  change heatMoment ν 128 ≤ (Real.sqrt D₀ / Real.sqrt 128) * heatMoment ν D₀ at e
  have b := Real.rpow_le_rpow (heatMomentNonneg ν 128) e (by norm_num : (0:ℝ) ≤ 1/4)
  rw [Real.mul_rpow c (heatMomentNonneg ν D₀)] at b
  unfold widenFactor wide
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (Real.rpow_nonneg
    (add_nonneg zero_le_one (heatMomentNonneg ν 1)) _)

theorem narrow_cost (px : Paths.PathData P F α μ X u) (cost : Cost P X k ρ D₀) :
    Cost P X k ρ 128 := by
  intro a b ha ab
  obtain ⟨C,hC,ic⟩ := cost a b ha ab
  have hp : 0 < widenFactor := by unfold widenFactor D₀; positivity
  refine ⟨widenFactor*C,mul_pos hp hC,?_⟩
  intro T hT d hd le x
  obtain ⟨i,q⟩ := ic T hT d hd le x
  have m : Measurable (atZoom (wide 128) X k d T x) :=
    zoomApply (Y := X (T-d).toNNReal) px.adapted.measurable
      (weightMeas (by norm_num : (0:ℝ) < 128) (1/4)) d k x
  have bound (w : Ω) :
      atZoom (wide 128) X k d T x w ≤ widenFactor * atZoom (wide D₀) X k d T x w :=
    narrow_le _
  have j := (i.const_mul widenFactor).mono' m.aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_of_nonneg (wideNonneg _ _)).trans_le (bound w))
  refine ⟨j,(integral_mono j (i.const_mul widenFactor) bound).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left q hp.le

theorem smaller_time {T a D : ℝ} (μ : FM) (hk : 0 ≤ k) (ha : 0 < a)
    (le : a ≤ T) : startBound μ k T D (1/4) ≤ startBound μ k a D (1/4) := by
  have ht := ha.trans_le le
  exact Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) measureReal_nonneg)
      (heatKernel_nonneg _ _))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha le
        (by linarith : -k - 1/2 ≤ 0)) measureReal_nonneg) (heatKernel_nonneg _ _))
    (by norm_num : (0:ℝ) ≤ 1/4)

theorem single_width (px : Paths.PathData P F α μ X u) (hk : 0 ≤ k)
    (law : ∀ t, P.map (X t) = K t μ)
    (mean : backwardHeat P F X) (z : zoomKernel K k)
    (spec : OneWidth K k ρ Φ) : Cost P X k ρ D₀ := by
  intro a b ha _
  obtain ⟨A,ha'⟩ := spec.cost
  let R := startBound μ k a 128 (1/4) + startBound μ k a D₀ (1/4)
  let C := |A| * R / a^ρ
  have hD : 0 < D₀ := by norm_num [D₀]
  have nonneg (D : ℝ) : 0 ≤ startBound μ k a D (1/4) :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) measureReal_nonneg)
      (heatKernel_nonneg _ _)) _
  have nr : 0 ≤ R := add_nonneg (nonneg _) (nonneg _)
  have nc : 0 ≤ C := div_nonneg (mul_nonneg (abs_nonneg _) nr) (Real.rpow_nonneg ha.le _)
  refine ⟨C+1,by linarith,?_⟩
  intro T hT d hd le x
  have ht := ha.trans_le hT.1
  have mw : Measurable (wide D₀) := weightMeas hD (1/4)
  have i : Integrable (atZoom (wide D₀) X k d T x) P :=
    weightObservation px.adapted px.initial mean hD (by norm_num [mem_Icc] :
      (1/4:ℝ) ∈ Icc (0:ℝ) 1) hd k T x
  have start (D : ℝ) (p : 0 < D) :
      wide D (focus T k x μ) ≤ startBound μ k a D (1/4) :=
    (startPowerBound μ k x ht p (by norm_num : (0:ℝ) ≤ 1/4)).trans
      (smaller_time μ hk ha hT.1)
  have eq : (∫ w, atZoom (wide D₀) X k d T x w ∂P) =
      unitQ K k (d/T) (wide D₀) (focus T k x μ) := by
    rw [← scaledRead z mw hd le x μ,← law]
    exact (integral_map_of_stronglyMeasurable
      (show Measurable (X (T-d).toNNReal) from px.adapted.measurable)
      (mw.comp (focusMeas d k x)).stronglyMeasurable).symm
  have hd' : 0 < d/T := div_pos hd ht
  have hr : (d/T)^ρ ≤ (d/a)^ρ := Real.rpow_le_rpow hd'.le
    (div_le_div_of_nonneg_left hd.le ha hT.1) spec.positive.le
  have term : 0 ≤ wide 128 (focus T k x μ) + wide D₀ (focus T k x μ) :=
    add_nonneg (wideNonneg _ _) (wideNonneg _ _)
  refine ⟨i,eq.trans_le ((ha' _ hd' ((div_le_one ht).mpr le) _).trans ?_)⟩
  calc
    _ ≤ |A| * (d/a)^ρ * R :=
      mul_le_mul (mul_le_mul (le_abs_self _) hr (Real.rpow_nonneg hd'.le _) (abs_nonneg _))
        (add_le_add (start 128 (by norm_num)) (start D₀ hD)) term (by positivity)
    _ = C * d^ρ := by rw [Real.div_rpow hd.le ha.le]; unfold C; ring
    _ ≤ (C+1) * d^ρ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd.le _)

theorem restart (px : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ t, Shift.Transition P F X t (K t)) (z : zoomKernel K k)
    (spec : OneWidth K k ρ Φ) : restartInput P F Φ X k ρ := by
  intro h T x hh ht
  have big : 0 < 402*h := by positivity
  have le : h ≤ 402*h := by linarith
  have i := dominatedObservation px.adapted px.initial mean spec.meas spec.dom hh k T x
  have cp := zoomConditional px.adapted tr z spec.meas hh le ht x i
  exact cp.mono fun w hw =>
    hw.trans (spec.eigen _ (div_pos hh big) ((div_le_one big).mpr le) _)

theorem scaling_nonneg (ha : 1 < α) (ha' : α ≤ 2) (hg' : γ < 1) :
    0 ≤ SHEClosed.Joint.scaling α γ := by
  have h : 0 < α - α*γ :=
    sub_pos.mpr (mul_lt_of_lt_one_right (zero_lt_one.trans ha) hg')
  exact div_nonneg (by linarith : 0 ≤ 3-α) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.le)

section Actual
universe w
variable {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
    {A : Paths.Process S} {f : Paths.Field S}

theorem white_marginal {W : WhiteNoise Q G} (hx : Gaussian.Solution W γ μ A f)
    (spec : OneWidth (Shift.whiteKernel.{w} hx.admissible)
      (SHEClosed.Joint.scaling 2 γ) ρ Φ) :
    Marginal Q G A (SHEClosed.Joint.scaling 2 γ) ρ Φ := by
  have z := whiteZoomKernel W hx.admissible
    (Local17.Physical.white_exists_all.{w} hx.admissible)
  have mean := gaussianBackwardHeat hx.weakSolution
  have tr := Shift.white_transition hx
  have law := Shift.white_from_state (Shift.white_start_iff.mp hx).2
  exact ⟨restart hx.paths mean tr z spec,
    single_width hx.paths (scaling_nonneg (by norm_num : (1:ℝ) < 2) le_rfl hx.admissible.2)
      law mean z spec⟩

theorem jump_marginal {a : Stable.Index} {D : Stable.MarkedPRM a Q G}
    (hx : Stable.LocalSolution D γ μ A f)
    (spec : OneWidth (Shift.jumpKernel.{w} (b := a) hx.admissible)
      (SHEClosed.Joint.scaling a.val γ) ρ Φ) :
    Marginal Q G A (SHEClosed.Joint.scaling a.val γ) ρ Φ := by
  have z := jumpZoomKernel D hx.admissible
    (Local17.Physical.jump_exists_all.{w} (a := a) hx.admissible)
  have mean := stableBackwardHeat hx.weakSolution
  have tr := Shift.jump_transition hx
  have law := Shift.jump_from_state (Shift.jump_start_iff.mp hx).2
  exact ⟨restart hx.paths mean tr z spec,
    single_width hx.paths (scaling_nonneg a.property.1 a.property.2.le hx.admissible.2)
      law mean z spec⟩

end Actual

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.OneWidth
#print axioms CriticalGeometry.DF5.OneWidth
#check @CriticalGeometry.DF5.Cost
#print axioms CriticalGeometry.DF5.Cost
#check @CriticalGeometry.DF5.Marginal
#print axioms CriticalGeometry.DF5.Marginal
#check @CriticalGeometry.DF5.narrow_le
#print axioms CriticalGeometry.DF5.narrow_le
#check @CriticalGeometry.DF5.narrow_cost
#print axioms CriticalGeometry.DF5.narrow_cost
#check @CriticalGeometry.DF5.smaller_time
#print axioms CriticalGeometry.DF5.smaller_time
#check @CriticalGeometry.DF5.single_width
#print axioms CriticalGeometry.DF5.single_width
#check @CriticalGeometry.DF5.restart
#print axioms CriticalGeometry.DF5.restart
#check @CriticalGeometry.DF5.scaling_nonneg
#print axioms CriticalGeometry.DF5.scaling_nonneg
#check @CriticalGeometry.DF5.white_marginal
#print axioms CriticalGeometry.DF5.white_marginal
#check @CriticalGeometry.DF5.jump_marginal
#print axioms CriticalGeometry.DF5.jump_marginal

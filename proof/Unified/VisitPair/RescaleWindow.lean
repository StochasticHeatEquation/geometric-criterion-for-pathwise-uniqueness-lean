import Unified.VisitPair.RescaleRequests

/- Ordinary second visit in physical coordinates. The subsequent bias,
conditioning at s₁ and summation of the observations belong to many-samples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16 Local18.Focus
open Local17.Physical (powerIndex)

universe w j
variable {α γ u k x H C e R U B : ℝ}

theorem focus_radius (hu : 0 < u) (k x R : ℝ) (μ : State) :
    mass (ball 0 R) (focus u k x μ) =
      mass (ball x (R*Real.sqrt u)) μ / weight u k := by
  have h : (fun y : ℝ => (y-x)/Real.sqrt u) ⁻¹' ball 0 R =
      ball x (R*Real.sqrt u) := by
    ext y
    change (0-R < (y-x)/Real.sqrt u ∧ (y-x)/Real.sqrt u < 0+R) ↔
      (x-R*Real.sqrt u < y ∧ y < x+R*Real.sqrt u)
    rw [zero_sub,zero_add,lt_div_iff₀ (Real.sqrt_pos.mpr hu),
      div_lt_iff₀ (Real.sqrt_pos.mpr hu),neg_mul]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [focus_mass hu k x μ (show MeasurableSet (ball 0 R) from measurableSet_Ioo),h]

variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Paths.Process Ω}

def secondPhysical (P : Measure Ω) (X Y : Paths.Process Ω) (u k x : ℝ)
    (s : ℝ≥0) (R U η : ℝ) :=
  ∫ ω in {ω | mass (ball x (R*Real.sqrt u)) (Y (u.toNNReal*s) ω) ≤ U*η ∧
      heat (2*u) x (Y (u.toNNReal*s) ω) ≤ U*u^k},
    Z X Y (u.toNNReal*s) (ball x (R/4*Real.sqrt u)) ω ∂P

theorem second_units (hu : 0 < u) (k x : ℝ) (s : ℝ≥0) (R U θ : ℝ) :
    secondObs P (scaledPath u k x X) (scaledPath u k x Y) s R U θ =
      secondPhysical P X Y u k x s R U (θ*weight u k) / weight u k := by
  have ev : secondEvent (scaledPath u k x Y) s R U θ =
      {ω | mass (ball x (R*Real.sqrt u)) (Y (u.toNNReal*s) ω) ≤ U*(θ*weight u k) ∧
        heat (2*u) x (Y (u.toNNReal*s) ω) ≤ U*u^k} := by
    ext ω
    simp only [secondEvent,scaledPath,wide,mem_ofPred_eq,focus_radius hu,
      focus_heat hu (by norm_num : (0:ℝ) < 2),div_le_iff₀ (weight_pos hu k),
      div_le_iff₀ (Real.rpow_pos_of_pos hu k),mul_assoc]
  have gap_eq : Z (scaledPath u k x X) (scaledPath u k x Y) s (core R) =
      fun ω => Z X Y (u.toNNReal*s) (ball x (R/4*Real.sqrt u)) ω / weight u k := by
    funext ω
    simp only [Z,diff,scaledPath,core,focus_radius hu,sub_div]
  rw [secondObs,ev,gap_eq,integral_div,secondPhysical]

variable [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ms}
    [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {v v' : Paths.Field Ω}

theorem second_physical_request {win : SecondWindow.{w} α γ H C R B U}
    {slot : Slot} {hu : 0 < u} (hk : k = powerIndex α γ)
    (bound : RequestBound (SecondWindow.requestTwo.{w,j} win slot k u 2 1 hu
      (by norm_num) zero_lt_one) b.ξ b.A e)
    (hx : |x| ≤ 2) (p : SchemePath d b.scheme γ (μ+ν) X v)
    (q : SchemePath d b.scheme γ μ Y v') (hH : 0 < H)
    (hm : heat (H*u) x μ ≤ C*u^k)
    (hs : ν.toMeasure (site u x)ᶜ = 0) (hz : total ν ≤ weight u k) :
    B*slot.2.val*total ν - weight u k*e ≤
      secondPhysical P X Y u k x slot.1.val R U (slot.2.val*weight u k) := by
  have hw := weight_pos hu k
  have hm' : heat H 0 (focus u k x μ) ≤ C := by
    rw [focus_heat hu hH, div_le_iff₀ (Real.rpow_pos_of_pos hu k)]
    exact hm
  have hz' : total (focus u k x ν) ≤ 1 := by
    rw [focus_total hu,div_le_one hw]
    exact hz
  have a := second_actual_request (win:=win) (slot:=slot) (hu:=hu)
    (d:=d) (b:=b) hk bound hx p q hm' (focus_support hu k x hs) hz'
  rw [second_units hu,focus_total hu] at a
  have r := (le_div_iff₀ hw).mp a
  rw [sub_mul,mul_assoc (B*slot.2.val),div_mul_cancel₀ _ hw.ne',mul_comm e] at r
  exact r

end Unified.VisitPair

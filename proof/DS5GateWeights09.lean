import DS5R16Ticket
import DS5R16Index
import DS5GateCanonical09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.RealRows
open RectangleScreen (Label t x)
open Unified.DotTakeover.Zoom (flag)
open scoped NNReal ENNReal ProbabilityTheory Classical
namespace DS5.Gate09
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q Q H a β K A D L B k b c C h R p₀ B₀ γ : ℝ}
    {U : Paths.Process Ω} {N : ℕ} {μ : State} {v₀ : Label h → Ω → ℝ}

/-- The literal R16 Eligible predicate under the L09 namespace. -/
def Eligible {Ω : Type v} [m : MeasurableSpace Ω] {h : ℝ}
    (F : Filtration ℝ≥0 m) (U : Paths.Process Ω) (w : Label h → Ω → ℝ)
    (k β L b C : ℝ) (N : ℕ) : Prop :=
    (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        (∀ z e R, Real.sqrt h ≤ R → R ≤ 2 →
          ∑ i ∈ Finset.univ.filter (fun i => RectangleScreen.d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          RectangleScreen.zoom h k (x j) V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C

omit [IsProbabilityMeasure P] in
theorem eligible_screen (e : Eligible F U v₀ k β L b C N)
    (hh : 0 < h) (i : labels h) (p : Trial P F Q H (k+1/2) K A h)
    (time : (p.t:ℝ) = i.val.1) (space : p.x = i.val.2)
    (weights : p.w =ᵐ[P] byLabel hh v₀ i) :
    Screen p U k L b C N := by
  obtain ⟨j,rfl⟩ := (labels_bijective hh).2 i
  have ht : p.t = t j := NNReal.eq time
  have hx : p.x = x j := space
  filter_upwards [weights] with z hz
  rw [read_label] at hz
  rw [ht,hx,hz]
  exact e.2.2.2 j z

/-- A prefix record holding the real time, site and weight before a cut
    or any killed path is chosen. Its unused tail coordinates are zero.
    The ticket transfers to the final trial with the same prefix. -/
def seed (P : Measure Ω) [IsProbabilityMeasure P] (Q H K : ℝ) (hA : 0 ≤ A)
    (e : Eligible F U v₀ k β L b C N) (hh : 0 < h) (i : labels h) :
    Trial P F Q H (k+1/2) K A h where
  t := i.val.1.toNNReal
  x := i.val.2
  tx := by
    have h₁ : (5:ℝ)/4 ≤ i.val.1 := i.property.1.1
    rw [Real.coe_toNNReal _ (by linarith)]
    exact ⟨h₁,i.property.1.2,abs_le.mpr i.property.2.1⟩
  J := fun _ => {y | |y-i.val.2| < K * h^(1/Q)}
  step := fun r hr => ⟨h,hh,by rw [sub_self]; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1),rfl⟩
  w := byLabel hh v₀ i
  wm := byLabel_meas hh e.1 i
  wb := ae_of_all _ (e.2.1 _)
  cut := ∅
  mc := @MeasurableSet.empty Ω (F i.val.1.toNNReal)
  M := fun _ _ => 0
  mart := martingale_zero ℝ _ _
  mn := fun _ _ => ae_of_all _ fun _ => le_rfl
  exitBound := ae_of_all _ fun _ => mul_nonneg hA (Real.rpow_nonneg hh.le _)
  mass := fun _ _ => 0
  dom := fun _ _ => ae_of_all _ fun _ => le_rfl
  X := fun _ _ _ => 0
  xm := fun _ _ _ _ => measurable_const
  xn := fun _ _ => ae_of_all _ fun _ _ _ => le_rfl
  loc := fun v hv => ⟨fun _ _ => (v : WithTop ℝ≥0),monotone_const,fun _ => isStoppingTime_const F v,
    fun _ _ => WithTop.coe_le_coe.mpr hv.1,ae_of_all _ fun _ => Eventually.of_forall fun _ => le_rfl,
    fun _ => martingale_zero ℝ _ _⟩
  endpoint := fun _ _ => EventuallyEq.rfl
  bound := fun _ _ _ _ => ae_of_all _ fun _ => le_rfl

theorem seed_screen (e : Eligible F U v₀ k β L b C N) (hh : 0 < h) (hA : 0 ≤ A)
    (i : labels h) : Screen (seed P Q H K hA e hh i) U k L b C N := by
  refine eligible_screen e hh i _ ?_ rfl EventuallyEq.rfl
  change (i.val.1.toNNReal:ℝ) = i.val.1
  exact Real.coe_toNNReal i.val.1 (by
    have hi : (5:ℝ)/4 ≤ i.val.1 := i.property.1.1
    linarith)

#print axioms eligible_screen
#print axioms seed_screen
end DS5.Gate09

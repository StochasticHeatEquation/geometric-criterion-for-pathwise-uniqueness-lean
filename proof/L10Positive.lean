import L10Physical
import L10Cut

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

theorem nonnegative_clipped (D : MarkedPRM δ P F)
    (he : 0 < ε) (hm : 0 < M) (hem : ε ≤ M)
    (hc : Multiplier F (active k) c K) (hn : ∀ t ω y, 0 ≤ c t ω y)
    (hη : 0 < η) (hf : Weighted P F S η f)
    (hx : EqualOn P S f (step (cutOp D k he hm S) ν (correction δ M) c (up f))) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ slice f ω z := by
  let g := c * up f
  have hg := (prod_weight hc (wt_up hf)).field hη
  have hg0 : ∀ t ω y, 0 ≤ g t ω y :=
    fun t ω y => mul_nonneg (hn _ _ _) (le_max_right _ _)
  have hgk : ∀ t ω y, y ∉ active k → g t ω y = 0 := by
    intro t ω y hy
    simp [g,hc.supp t ω y hy]
  have hh : Tail.Pred F (input S g) := drive_pred freeHeat (scalar_mul F 1) hg.pred S
  have hs : Theory10.Square P S (active k) (input S g) :=
    (drive_mem MeasurableSet.univ freeHeat (scalar_mul F 1) hg.pred (field_square hg)
      (le_refl S)).mono fun _ hw => hw.mono_measure
        (Measure.restrict_mono_set timeSpace (show Ioc 0 S ×ˢ active k ⊆ Ioc 0 S ×ˢ univ
          from fun _ h => ⟨h.1,trivial⟩))
  let I := input S g
  let J := (cutOp D k he hm S).vector I
  have hj := cutJump D k he hm hg
  have hi := step_read (ν:=ν) (d:=correction δ M)
    (cutSpec D k he hm S).adapt hη hc (wt_up hf)
  let q := ∫ r in Ioi ε, r ∂marks δ
  let L := |q| * K
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) hc.nonneg
  have hb : ∀ s ω y, q * c s ω y ≤ L := by
    intro s ω y
    calc
      _ ≤ |q * c s ω y| := le_abs_self _
      _ = |q| * ‖c s ω y‖ := by rw [abs_mul,Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc.bound _ _ _) (abs_nonneg _)
  filter_upwards [hx,hi,cap_drift δ M hg.pred hg0 hgk hs,hs,
    raw_graph he hem hh hs hj,raw_integrable D he M hh hs,
    D.sigmaFinite_ae,(hf.field hη).mem,hg.mem] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  let : SigmaFinite (D.N ω) := h7
  let R := ∫ p in block S k ε M, atomInput I ω p ∂D.N ω
  let Y := ∫ p, vecTest I ω p ∂box S (active k)
  let A := Conv.init S ν
  let C := vectorDrift δ S (active k) M I ω
  have heq : A + R - q • Y = A + (J S ω - C) := by
    rw [add_sub_assoc]
    exact congrArg (A + ·) h5.symm
  have hw : slice f ω =ᵐ[Clock.spaceTime S] ⇑(A + R - q • Y) := by
    rw [heq]
    filter_upwards [h1.trans h2,h3,strip_sub (J S ω) C S,strip_add A (J S ω-C) S]
      with z hw hd hv ha
    rw [hw,ha,Pi.add_apply,hv,Pi.sub_apply,sub_eq_add_neg,mildValue,Pi.add_apply,
      Group16Stop.value,hd]
  have hh' := damped_equation hL (initial_nonneg S ν hL)
    (raw_nonneg (D:=D) he hg.pred hg0 hL h6)
    (drift_decay hL hg.pred hg0 hgk h4) hw
  apply down_vanish hf.1 hL ω h8
  filter_upwards [hh',strip_time S] with z h hz
  exact down_le hL hb h8 h9 hz h

end SHEUnified.TriHeat.JumpBand
end

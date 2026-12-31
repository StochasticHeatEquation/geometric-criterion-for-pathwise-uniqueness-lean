import L36Visits.Paper
import Unified.VisitPair.RescaleWindow

/- Pull the common error back to the original physical processes. The
source measure can charge the endpoints of the support interval. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w j i
variable {α γ H C₂ c C R B U : ℝ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open Local18.Focus (focus zoomLaw)
open Laplace30 (Vanishing Regularization)

namespace Paper
variable {u M x : ℝ}

theorem closed_support (hu : 0 < u) (k x : ℝ) {ν : State}
    (h : ν.toMeasure (Icc (x - Real.sqrt u) (x + Real.sqrt u))ᶜ = 0) :
    supported (focus u k x ν) := by
  have e : (fun z : ℝ => (z-x)/Real.sqrt u) ⁻¹' Icc (-1) 1 =
      Icc (x-Real.sqrt u) (x+Real.sqrt u) := by
    ext z
    simp only [mem_preimage,mem_Icc,le_div_iff₀ (Real.sqrt_pos.mpr hu),
      div_le_iff₀ (Real.sqrt_pos.mpr hu)]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  change zoomLaw ν.toMeasure u k x (Icc (-1) 1)ᶜ = 0
  rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) measurableSet_Icc.compl,
    preimage_compl,e,h,mul_zero]

section
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Paths.Process Ω}

def physicalFirst (P : Measure Ω) (X Y : Paths.Process Ω) (u k x H C c : ℝ) :=
  ∫ ω in {ω | heat (H*u) x (Y u.toNNReal ω) ≤ C*u^k ∧
      c*weight u k ≤ mass (site u x) (X u.toNNReal ω)},
    Z X Y u.toNNReal (site u x) ω ∂P

theorem first_units (hu : 0 < u) (hH : 0 < H) (k x C c : ℝ) :
    firstObs P (scaledPath u k x X) (scaledPath u k x Y) H C c =
      physicalFirst P X Y u k x H C c / weight u k := by
  have ev : firstEvent (scaledPath u k x X) (scaledPath u k x Y) H C c =
      {ω | heat (H*u) x (Y u.toNNReal ω) ≤ C*u^k ∧
        c*weight u k ≤ mass (site u x) (X u.toNNReal ω)} := by
    ext ω
    simp only [firstEvent,scaledPath,mul_one,mem_ofPred_eq,focus_heat hu hH,focus_ball hu,
      div_le_iff₀ (Real.rpow_pos_of_pos hu k),le_div_iff₀ (weight_pos hu k)]
  have gap_eq : Z (scaledPath u k x X) (scaledPath u k x Y) 1 unit =
      fun ω => Z X Y u.toNNReal (site u x) ω / weight u k := by
    funext ω
    simp only [Z,diff,scaledPath,mul_one,focus_ball hu,sub_div]
  rw [firstObs,ev,gap_eq,integral_div,physicalFirst]
end

def bounds (α γ H C₂ c C R B U : ℝ) (S : Set Slot) (u M : ℝ)
    (r : Regularization α) (e : ℝ) : Prop :=
  let k := powerIndex α γ
  ∀ {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [_ip : IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [_fc : F.IsComplete P] [_fr : F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {v v' : Paths.Field Ω} {x : ℝ},
    b.ξ = r.ξ → b.A = r.D → |x| ≤ M →
    SchemePath d b.scheme γ (μ+ν) X v → SchemePath d b.scheme γ μ Y v' →
    ν.toMeasure (Icc (x-Real.sqrt u) (x+Real.sqrt u))ᶜ = 0 → total ν ≤ weight u k →
    (heat ((2*H+4)*u) x μ ≤ C₂*u^k →
      c*total ν - e ≤ physicalFirst P X Y u k x H C c) ∧
    ∀ s ∈ S, heat (H*u) x μ ≤ C*u^k →
      B*s.2.val*total ν - e ≤ secondPhysical P X Y u k x s.1.val R U (s.2.val*weight u k)

theorem physical (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U) (hc : 0 < c) (hb : 0 < B) (hH : 0 < H)
    {S : Set Slot} (hS : S.Finite) (hu : 0 < u) (M : ℝ)
    (r : ℕ → Regularization α) (hr : Vanishing r) :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n, bounds.{w} α γ H C₂ c C R B U S u M (r n) (e n) := by
  let k := powerIndex α γ
  have hw := weight_pos hu k
  let a := fun n => sSup (UniformVisit.errors.{w} α γ H C₂ c C R B U S u M (r n))
  have ha := UniformVisit.tends one two hc hb hS hu M r hr
  refine ⟨fun n => weight u k * a n,fun n => mul_nonneg hw.le (ha.1 n),?_,?_⟩
  · simpa only [mul_zero] using ha.2.const_mul (weight u k)
  intro n
  unfold bounds
  intro _ Ω ms P ip F fc fr d b μ ν X Y v v' x hξ hA hx p q hs hz
  let hT := Real.toNNReal_pos.mpr hu
  obtain ⟨aξ,aA,dx,dy⟩ := Dilation.pair (d:=d) (b:=b) hu x p q
  have hsize : total (focus u k x ν) ≤ 1 := by
    rw [focus_total hu,div_le_one hw]
    exact hz
  let t : Trial.{w} α γ :=
    { Ω := Ω, P := P, F := Local17.Zoom.changed F hT, d := Dilation.driver d hT x,
      b := Dilation.params b hT k x, μ := focus u k x μ, ν := focus u k x ν,
      supp := closed_support hu k x hs, size := hsize,
      X := scaledPath u k x X, Y := scaledPath u k x Y,
      v := Local17.Zoom.field u.toNNReal k x v, v' := Local17.Zoom.field u.toNNReal k x v',
      x := dx, y := dy }
  have g : UniformVisit.claims t H C₂ c C R B U S (a n) :=
    UniformVisit.all_at_once hc hb (r n) x t hx
      (by rw [← hξ]; exact aξ) (by rw [← hA]; exact aA)
  unfold UniformVisit.claims at g
  dsimp only [t] at g
  rw [focus_heat hu (by linarith : 0 < 2*H+4),focus_heat hu hH,focus_total hu,
    first_units hu hH] at g
  simp only [div_le_iff₀ (Real.rpow_pos_of_pos hu k)] at g
  constructor
  · intro hm
    have l := (le_div_iff₀ hw).mp (g.1 hm)
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hw.ne',mul_comm (a n)] at l
    exact l
  intro s hv hm
  have l := g.2 s hv hm
  rw [second_units hu,le_div_iff₀ hw,sub_mul,mul_assoc (B*s.2.val),div_mul_cancel₀ _ hw.ne',
    mul_comm (a n)] at l
  exact l

end Paper
end Unified.VisitPair

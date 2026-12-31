import DS5R17Mask

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 62000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open DS5.WhitePush (up down score cell)
open DS5.Ordered
open DS5.Gate09 (selected)
open Unified.DotTakeover.Zoom (flag)
variable {X : Paths.Process (WhiteSpace W)} {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ}

variable (a₀ : Signal W X τ y w₁ k b A (s J) R p₀)
namespace Signal
variable {small : s J ≤ 1/8}

def balance (σ : Bool) (r : ℝ≥0) : WhiteSpace W → ℝ :=
  if σ then gapAt a₀.S X τ (up W unitLaw τ y (s J)) id (r-τ)
  else gapAt (a₀.mask false) X τ id (down W unitLaw τ y (s J)) (r-τ)

theorem balance_inverse (r : ℝ≥0) (z : WhiteSpace W) :
    a₀.balance false r z = a₀.balance true r (down W unitLaw τ y (s J) z) := by
  let η := down W unitLaw τ y (s J)
  have inv : up W unitLaw τ y (s J) (η z) = z :=
    WhitePush.inverse_T W unitLaw _ z
  have back : z ∈ a₀.mask false ↔ η z ∈ a₀.S := Iff.rfl
  by_cases e : z ∈ a₀.mask false
  · simp only [balance,Bool.false_eq_true,if_false,if_true,gapAt,afterCut,
      indicator_of_mem e,indicator_of_mem (show down W unitLaw τ y (s J) z ∈ a₀.S from back.mp e),id_eq]
    unfold η at inv
    rw [inv]
  · simp only [balance,Bool.false_eq_true,if_false,if_true,gapAt,afterCut,
      indicator_of_notMem e,indicator_of_notMem (show down W unitLaw τ y (s J) z ∉ a₀.S from back.not.mp e),sub_self]

theorem positive_bound (ha : 0 ≤ A) :
    ∀ᵐ z ∂law W unitLaw, a₀.balance true τ z ≤ A*(s J)^(k+1/2) := by
  have e := (ae_restrict_iff' ((history W unitLaw).le _ _ a₀.mc)).mp a₀.start
  filter_upwards [e] with z hz
  by_cases h : z ∈ a₀.S
  · have f := hz h
    simp only [balance,if_true,tsub_self,gapAt,afterCut,add_zero,
      indicator_of_mem h,id_eq,f.2.1,total_add,add_sub_cancel_left]
    exact f.2.2.2.1
  · simp only [balance,if_true,gapAt,afterCut,indicator_of_notMem h,sub_self]
    exact mul_nonneg ha (Real.rpow_nonneg (s_pos J).le _)

theorem balance_bound (ha : 0 ≤ A) (σ : Bool) :
    ∀ᵐ z ∂law W unitLaw, a₀.balance σ τ z ≤ A*(s J)^(k+1/2) := by
  cases σ
  · have e := (DotCM.Canon.qmp_T W unitLaw (-DotCM.unitCell (cell τ y (s J)))).ae
      (a₀.positive_bound ha)
    filter_upwards [e] with z hz
    rw [a₀.balance_inverse]
    exact hz
  · exact a₀.positive_bound ha

def path (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → WhiteSpace W → State) (σ : Bool) : Origin (WhiteSpace W) K q J where
  t := τ
  x := y
  tx := a₀.tx
  δ := a₀.initial σ
  tail := if σ then tail else fun r => tail r ∘ down W unitLaw τ y (s J)
  hk := hk
  small := small

variable (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → WhiteSpace W → State)

theorem inverse_measure (r : ℝ≥0) (z : WhiteSpace W) :
    (a₀.path hk small q tail false).ν r z =
      (a₀.path hk small q tail true).ν r (down W unitLaw τ y (s J) z) := by
  unfold Origin.ν
  rfl

theorem inverse_mass (r : ℝ≥0) (z : WhiteSpace W) :
    (a₀.path hk small q tail false).mass r z =
      (a₀.path hk small q tail true).mass r (down W unitLaw τ y (s J) z) := by
  unfold Origin.mass
  rw [inverse_measure]

theorem inverse_test (v r : ℝ≥0) (z : WhiteSpace W) :
    (a₀.path hk small q tail false).test v r z =
      (a₀.path hk small q tail true).test v r (down W unitLaw τ y (s J) z) := by
  unfold Origin.test
  rw [inverse_measure]
  rfl

theorem fixed_pull :
    FixedPull (law W unitLaw) a₀.S (up W unitLaw τ y (s J)) τ 2
      (a₀.path hk small q tail false).mass (a₀.path hk small q tail true).mass := by
  intro r _
  refine ae_of_all _ fun z => ?_
  have inv : down W unitLaw τ y (s J) (WhitePush.up W unitLaw τ y (s J) z) = z :=
    DotCM.Canon.T_inverse W unitLaw (DotCM.unitCell (cell τ y (s J))) z
  rw [inverse_mass,inv]

theorem inverse_right
    (right : Right (law W unitLaw) τ 2 (a₀.path hk small q tail true).mass) :
    Right (law W unitLaw) τ 2 (a₀.path hk small q tail false).mass := by
  have e := (DotCM.Canon.qmp_T W unitLaw (-DotCM.unitCell (cell τ y (s J)))).ae right
  filter_upwards [e] with z hz
  have same := funext fun r => a₀.inverse_mass hk small q tail r z
  rw [same]
  exact hz

end Signal
end DS5.RealRows

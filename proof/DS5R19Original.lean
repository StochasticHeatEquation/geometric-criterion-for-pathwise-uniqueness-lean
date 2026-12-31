import DS5R19Final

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
namespace DS5.RealRows.Front
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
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

open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.L14Increment (strict_fixed rigidData)
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)


variable {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ} {τ : ℝ}


namespace Native


/-- The automatic half-window does not contain stable indices. -/
theorem stable_gt_half (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1) :
    1/2 < powerIndex j.val γ := by
  have hj : 0 < j.val := zero_lt_one.trans j.property.1
  have ha : 1 ≤ γ * j.val := (div_le_iff₀ hj).mp hg.1
  have hpos : 0 < j.val - j.val * γ := by
    nlinarith only [mul_pos hj (sub_pos.mpr hg.2)]
  unfold powerIndex
  rw [lt_div_iff₀ (mul_pos two_pos hpos)]
  nlinarith only [ha, j.property.2]

/-- Bind the finite scales and their limit to the *given* return exponent.
No hypothesis about a second spectral kernel or a second mesh is used. -/
theorem supply_at_return (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ) :
    Supply γ τ (some j) := by
  obtain ⟨ρ,H,G,p,_,_⟩ := strict_fixed.{0} (some j) hg
  obtain ⟨eq,_⟩ := Growth19.same_window (ordered_ok (i:=some j) hg) p ret
  exact eq ▸ supply (j:=j) hg p

theorem original (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (shape : ShapeAt (orderedAlpha i) γ) (white : WhiteOnly γ τ i) :
    Goal γ i := by
  obtain ⟨ρ,H,G,p,_,_⟩ := strict_fixed.{0} i hg
  obtain ⟨eq,h⟩ := Growth19.same_window (ordered_ok hg) p ret
  exact at_shape hg p (h.mpr hr) shape (eq.symm ▸ white)

theorem original_dual (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (dual : L29Shape.DualStatement) (white : WhiteOnly γ τ i) :
    Goal γ i := by
  obtain ⟨ρ,H,G,p,_,_⟩ := strict_fixed.{0} i hg
  obtain ⟨eq,h⟩ := Growth19.same_window (ordered_ok hg) p ret
  exact at_dual hg p (h.mpr hr) dual (eq.symm ▸ white)

theorem marked_original (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (shape : Real.sqrt (3/2)-1/2 < powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ)) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  original (some j) hg ret hr shape (fun h => nomatch h)

theorem marked_original_dual (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1) (dual : L29Shape.DualStatement) :
    Goal γ (some j) :=
  original_dual (some j) hg ret hr dual (fun h => nomatch h)

/-- Inclusive lower range with only the original return and window. -/
theorem marked_original_low (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (small : powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  marked_original j hg ret hr (fun high => (small.not_gt high).elim)

/-- The lower parameter range is nonempty. This example concerns the range
only and does not stipulate a return law or its strict window. -/
theorem low_range :
    ∃ (j : Stable.Index) (γ : ℝ),
      (1/j.val ≤ γ ∧ γ < 1) ∧ 1/2 < powerIndex j.val γ ∧
      powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2 := by
  refine ⟨⟨19/10,by constructor <;> norm_num⟩,10/19,?_,?_,?_⟩
  · norm_num
  · norm_num [powerIndex]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hn := Real.sqrt_nonneg (3/2)
  change powerIndex (19/10) (10/19) ≤ _
  rw [show powerIndex (19/10) (10/19) = 11/18 by norm_num [powerIndex]]
  nlinarith only [hs,hn]

#check stable_gt_half
#print axioms stable_gt_half
#check supply_at_return
#print axioms supply_at_return
#check original
#print axioms original
#check original_dual
#print axioms original_dual
#check marked_original
#print axioms marked_original
#check marked_original_dual
#print axioms marked_original_dual
#check marked_original_low
#print axioms marked_original_low
#check low_range
#print axioms low_range

end Native
end DS5.RealRows.Front

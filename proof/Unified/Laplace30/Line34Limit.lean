import Unified.Laplace30.Line34Differentiate

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}


/- Closedness of the actual compensated readout, in the two L² norms. -/
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem read_limit (D : MarkedPRM δ P F) (C : DC30.Strip) (hm : 0 < M)
    {X : Lp ℝ 2 P} {U : Lp ℝ 2 (baseMeasure P)}
    {Y : ℕ → Lp ℝ 2 P} {W : ℕ → Lp ℝ 2 (baseMeasure P)}
    (hY : Tendsto Y atTop (𝓝 X)) (hW : Tendsto W atTop (𝓝 U))
    (p : PredictableField F f) (hu : ⇑U =ᵐ[baseMeasure P] Theory12.plain f)
    (h : ∀ᶠ n in atTop, ∃ g : ScalarField Ω,
      (⇑(W n) =ᵐ[baseMeasure P] Theory12.plain g) ∧ Read D C hm (Y n) g) :
    Read D C hm X f := by
  have i := (Lp.memLp U).ae_eq hu
  let V := truncatedValue D C hm p i
  have hi : ∀ᶠ n in atTop, ‖Y n - V‖ ^ 2 ≤
      DC30.variance δ M C * ‖W n - U‖ ^ 2 := by
    filter_upwards [h] with n hn
    obtain ⟨g,hg,q,j,he⟩ := hn
    have ey : Y n = truncatedValue D C hm q j := Lp.ext he
    rw [ey,lp_square (W n - U)]
    refine (truncated_bound D C hm q p j i).trans_eq ?_
    apply congrArg (fun v => DC30.variance δ M C * v)
    apply integral_congr_ae
    filter_upwards [hg,hu,Lp.coeFn_sub (W n) U] with z hz ha hs
    rw [hs,Pi.sub_apply,hz,ha]
  have hl := le_of_tendsto_of_tendsto
    (((hY.sub (tendsto_const_nhds (x:=V))).norm).pow 2)
    ((((hW.sub (tendsto_const_nhds (x:=U))).norm).pow 2).const_mul (DC30.variance δ M C)) hi
  have hz : ‖X - V‖ ^ 2 ≤ 0 := by simpa using hl
  have he : X = V := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hz (sq_nonneg _))))
  exact ⟨p,i,he ▸ EventuallyEq.rfl⟩

end Unified.Laplace30.DualOrder.Line34
end

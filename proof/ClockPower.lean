import WeightedLocal
import OriginalDynkin

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {p : Unified.Theory11.Path I} {v : ℝ}

/-- The factor of the mesh in the Laplace pairing is part of the test. -/
def meshWeight (M : Model I) (w : I → ℝ) (i : I) := M.l * w i

def jumpPower (M : Model I) (α : Stable.Index) (w : I → ℝ) (a : State I) :=
  ∑ i, M.l * (w i * (M.e i * M.b (a i))) ^ α.val

def cellDrift (M : Model I) (w : I → ℝ) (a : State I) :=
  cellForm (meshWeight M w) (heat M a)

def pathRate (M : Model I) (α : Stable.Index) (w : I → ℝ) (a : State I) :=
  jumpPower M α w a - cellDrift M w a

theorem weight_nn (M : Model I) (hw : ∀ i, 0 ≤ w i) (i : I) :
    0 ≤ meshWeight M w i := mul_nonneg M.hl.le (hw i)

theorem jump_argument_nn (M : Model I) (hw : ∀ i, 0 ≤ w i) (a : State I) (i : I) :
    0 ≤ w i * (M.e i * M.b (a i)) := by
  have he : 0 ≤ M.e i := by rcases M.binary i with h|h <;> simp [h]
  exact mul_nonneg (hw i) (mul_nonneg he (M.nonneg _))

theorem jumpPower_nn (M : Model I) (α : Stable.Index)
    (hw : ∀ i, 0 ≤ w i) (a : State I) : 0 ≤ jumpPower M α w a :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg M.hl.le (Real.rpow_nonneg (jump_argument_nn M hw a i) _)

theorem jumpPower_cont (M : Model I) (α : Stable.Index) (w : I → ℝ) :
    Continuous (jumpPower M α w) := by
  obtain ⟨K,hK⟩ := M.lip
  have hb := hK.continuous
  unfold jumpPower
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact (Real.continuous_rpow_const (zero_lt_one.trans α.property.1).le).comp
    (continuous_const.mul (continuous_const.mul (hb.comp (continuous_apply i))))

theorem cadlag_clock_int {g : State I → ℝ} (hg : Continuous g)
    (hp : IsCadlag p) (t : ℝ≥0) :
    IntegrableOn (fun u => g (p u)) (Ioc 0 t) Unified.Theory11.clock := by
  have hd := hp.continuous_comp hg
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hd.continuous_comp continuous_norm) (isCompact_Icc (a := (0:ℝ≥0)) (b := t))).bddAbove
  refine (integrableOn_const (μ := Unified.Theory11.clock) (s := Ioc 0 t) (C := B)
    (by rw [clock_Ioc (show (0:ℝ≥0) ≤ t from bot_le)]; finiteness)).mono'
      hd.isRightContinuous.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hB ⟨u,⟨hu.1.le,hu.2⟩,rfl⟩

theorem cellDrift_int (M : Model I) (w : I → ℝ) (hp : IsCadlag p) (t : ℝ≥0) :
    IntegrableOn (fun s => cellDrift M w (p s)) (Ioc 0 t) Unified.Theory11.clock :=
  integrable_finsetSum _ fun i _ => (heat_int M i hp 0 t).const_mul (meshWeight M w i)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.weight_nn
#print axioms Unified.Theory12.DC30.weight_nn
#check Unified.Theory12.DC30.jumpPower_nn
#print axioms Unified.Theory12.DC30.jumpPower_nn
#check Unified.Theory12.DC30.jumpPower_cont
#print axioms Unified.Theory12.DC30.jumpPower_cont
#check Unified.Theory12.DC30.cadlag_clock_int
#print axioms Unified.Theory12.DC30.cadlag_clock_int
#check Unified.Theory12.DC30.cellDrift_int
#print axioms Unified.Theory12.DC30.cellDrift_int

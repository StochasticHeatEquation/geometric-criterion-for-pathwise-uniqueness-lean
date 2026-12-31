import SumDrain
import OriginalPoisson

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

open Unified.Local16 (driver)
open Unified.Stable.Laplace
variable {a : State I} {w : I → ℝ}

def cellField (M : Model I) (X : Ω → Unified.Theory11.Path I) (w : I → ℝ) :=
  ∑ i : I, fun ω t y => w i * siteRate M i X ω t y

def cellForm (w : I → ℝ) (a : State I) : ℝ := ∑ i, w i * a i

theorem field_pos (M : Model I) (X : Ω → Unified.Theory11.Path I)
    (hw : ∀ i, 0 ≤ w i) (ω : Ω) (t : ℝ≥0) (y : ℝ) :
    0 ≤ cellField M X w ω t y := by
  simp only [cellField,Finset.sum_apply]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
  have he : 0 ≤ M.e i := by rcases M.binary i with h|h <;> simp [h]
  unfold siteRate
  split
  · exact div_nonneg (mul_nonneg he (M.nonneg _)) M.hl.le
  · exact le_rfl

theorem weighted_integrals {R : I → ℝ≥0 → Ω → ℝ}
    (h : ∀ i, Compensated N (whole M i X) (R i)) (w : I → ℝ) (D : Finset I) :
    Compensated N (driver (∑ i ∈ D, fun ω t y => w i * siteRate M i X ω t y))
      (∑ i ∈ D, fun t ω => w i * R i t ω) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : driver (0 : Ω → ℝ≥0 → ℝ → ℝ) = 0 := by funext z; simp [driver]
    rw [hzero]
    exact Compensated.zero N
  | @insert i D hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have he : ∀ f g : Ω → ℝ≥0 → ℝ → ℝ, driver ((fun ω t y => w i * f ω t y) + g) =
        (fun z => w i * driver f z) + driver g := by
      intro f g; funext z; simp [driver,add_mul,mul_assoc]
    rw [he,siteRate_eq]
    exact ((h i).mul (w i)).add ih

theorem comp_zero {g : Ω × Stable.Point → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (h : Compensated N g J) : ∀ᵐ ω ∂P, J 0 ω = 0 := by
  filter_upwards [h.weight_zero (fun _ => 0)] with ω hw
  simp only [Laplace.weight,area_zero] at hw
  have he := Real.exp_injective hw
  linarith

theorem weighted_forever (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ R : ℝ≥0 → Ω → ℝ, Compensated N (driver (cellField M X w)) R ∧
      (∀ z, 0 ≤ driver (cellField M X w) z) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, cellForm w (X ω t) =
        cellForm w a + (∫ u in Ioc 0 t, cellForm w (heat M (X ω u)) ∂Unified.Theory11.clock)
          + R t ω := by
  choose R hR ad cad e using fun i => forever_increments hx i
  have hh := weighted_integrals hR w Finset.univ
  refine ⟨_,hh,fun z => mul_nonneg (field_pos M X hw _ _ _) (le_max_right ..),?_⟩
  filter_upwards [ae_all_iff.mpr e,ae_all_iff.mpr fun i => comp_zero (hR i)] with ω he hz t
  have eq (i : I) := he i 0 t le_rfl (show 0 ≤ t from bot_le)
  simp only [(hx t).start,hz,sub_zero] at eq
  unfold cellForm
  rw [integral_finsetSum _ (fun i _ => (heat_int M i ((hx t).paths ω) 0 t).const_mul (w i))]
  simp only [eq,mul_add,integral_const_mul,Finset.sum_add_distrib,Finset.sum_apply]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.field_pos
#print axioms Unified.Theory12.DC30.field_pos
#check Unified.Theory12.DC30.weighted_integrals
#print axioms Unified.Theory12.DC30.weighted_integrals
#check Unified.Theory12.DC30.comp_zero
#print axioms Unified.Theory12.DC30.comp_zero
#check Unified.Theory12.DC30.weighted_forever
#print axioms Unified.Theory12.DC30.weighted_forever

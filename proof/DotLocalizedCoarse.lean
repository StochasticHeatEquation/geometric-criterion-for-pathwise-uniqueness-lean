import DotLocalizedShort
import DotLocalizedMean

/-! Insert the heat penalty in the coarse lower bound, and compare with the fixed unit interval. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def stretch (H : ℝ) := (Real.sqrt (2*Real.pi*3))⁻¹ * Real.sqrt (2*Real.pi*H)

theorem stretch_nn (H : ℝ) : 0 ≤ stretch H := by unfold stretch; positivity

theorem heat_compare {H : ℝ} (hH : 32 ≤ H) (t : Query) (x : ℝ) :
    heatKernel (2+(t.v:ℝ)) x ≤ stretch H * heatKernel H x := by
  have h1 : 1 ≤ (t.v:ℝ) := by exact_mod_cast t.hv
  have h2 : (t.v:ℝ) ≤ 2 := by exact_mod_cast t.hv'
  have hp : 0 < H := by linarith
  have ht : 0 < 2+(t.v:ℝ) := by linarith
  have hc : (Real.sqrt (2*Real.pi*(2+(t.v:ℝ))))⁻¹ ≤ (Real.sqrt (2*Real.pi*3))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have he : -(x^2)/(2*(2+(t.v:ℝ))) ≤ -(x^2)/(2*H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (sq_nonneg _))
  simp only [heatKernel,ite_eq_left hp,ite_eq_left ht,stretch]
  refine (mul_le_mul hc (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  have hn : 0 < Real.sqrt (2*Real.pi*H) := by positivity
  field_simp

theorem avg_le {H C : ℝ} (hH : 32 ≤ H) (t : Query) {μ : State} (hc : avg H μ ≤ C) :
    avg (2+(t.v:ℝ)) μ ≤ stretch H * C := by
  have h := integral_mono (avg_int (by positivity : 0 < 2+(t.v:ℝ)) μ)
    ((avg_int (by linarith : 0 < H) μ).const_mul (stretch H)) (heat_compare hH t)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (stretch_nn _))

theorem loss_price {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.exp (-x) - Real.exp (-(x+y)) ≤ y := by
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h := mul_le_mul_of_nonneg_left (loss_le y) (Real.exp_pos (-x)).le
  unfold loss at h
  rw [neg_add,Real.exp_add]
  linarith only [h,mul_le_mul_of_nonneg_right he hy]

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

theorem Flow.low (h : Flow ρ f) (heat : MeanHeat ρ f)
    (t : Query) {R H C m : ℝ} (hr : 8 ≤ R) (hH : 32 ≤ H) {ε : ℝ≥0}
    (he : (ε:ℝ)*(stretch H*C) ≤ m) {μ : State} (hc : avg H μ ≤ C)
    (hb : 2*m ≤ lap ρ f t.v (t.big R) μ) :
    m ≤ lap ρ f t.v (t.full R ε) μ := by
  obtain ⟨_,hi,hm⟩ := heat μ t.v (lt_of_lt_of_le zero_lt_one t.hv)
  have h1 := (lower (t.big R)).int (P:=ρ) (states_meas h.meas (μ,μ) t.v)
  have h2 := (lower (t.full R ε)).int (P:=ρ) (states_meas h.meas (μ,μ) t.v)
  have hh : lap ρ f t.v (t.big R) μ - lap ρ f t.v (t.full R ε) μ ≤
      ∫ w, (ε:ℝ)*avg 2 (states f (μ,μ) t.v w).1 ∂ρ := by
    unfold lap valAt
    rw [← integral_sub h1 h2]
    apply integral_mono (h1.sub h2) (hi.const_mul _)
    intro w
    let y := (states f (μ,μ) t.v w).1
    change (t.big R).price y - (t.full R ε).price y ≤ _
    unfold Test.price
    rw [t.full_eq hr]
    exact loss_price ((t.big R).nn y) ((penalty ε).nn y)
  rw [integral_const_mul,hm] at hh
  have hp := (mul_le_mul_of_nonneg_left (avg_le hH t hc) (show 0 ≤ (ε:ℝ) from ε.2)).trans he
  linarith only [hh.trans hp,hb]

theorem Flow.high (h : Flow ρ f) (t : Query) {R : ℝ} (hr : 8 ≤ R)
    (ε : ℝ≥0) (μ ν : State) :
    lap ρ f t.v (t.full R ε) (μ+ν) ≤ lap ρ f t.v t.unit ν := by
  have ho : Along ν (μ+ν) := by
    change ν.toMeasure ≤ μ.toMeasure + ν.toMeasure
    apply Measure.le_iff'.mpr
    intro A
    rw [add_apply]
    exact le_add_self
  refine (h.lap_rev t.v (t.full R ε) ho).trans ?_
  apply integral_mono ((lower (t.full R ε)).int (states_meas h.meas (ν,ν) t.v))
    ((lower t.unit).int (states_meas h.meas (ν,ν) t.v))
  exact fun w => Real.exp_le_exp.mpr (neg_le_neg (t.unit_le hr ε _))

end DotIntegrals.Localized
end

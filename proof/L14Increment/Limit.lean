import L14Increment.StableExponent
import L14Increment.WhiteExponent

/-! The actual conditional compensated exponent of the increment converges,
including along varying ordered input amplitudes and at the white endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Local17.Physical

def row (i : Option Stable.Index) (n : ℕ) := originalBand (k:=n+2) (by omega) i

theorem alpha_range (i : Option Stable.Index) : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
  cases i with
  | none => exact ⟨one_lt_two,le_rfl⟩
  | some a => exact ⟨a.property.1,a.property.2.le⟩

theorem row_scale (i : Option Stable.Index) :
    Tendsto (fun n => rate (source i) (row i n).lo * (row i n).scale^2) atTop (𝓝 0) := by
  cases i with
  | some a => exact (stable_error_zero a).comp (tendsto_add_atTop_nat 2)
  | none =>
    refine ((white_error_zero).comp (tendsto_add_atTop_nat 2)).congr' ?_
    filter_upwards with n
    have h : (1:ℝ) < ((n+2:ℕ):ℝ) := by norm_cast; omega
    exact congrArg (· * (whiteScale ((n+2:ℕ):ℝ))^2)
      (Band.startMark_rate Tight.auxiliaryIndex (whiteRate_pos h)).symm

theorem exponent_bound (i : Option Stable.Index) (n : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (row i n).exponent A ≤ A^orderedAlpha i := by
  cases i with
  | none =>
    change _ ≤ A^(2:ℝ)
    rw [Real.rpow_two]
    exact (Band.white_bounds _ (k:=n+2) (by omega) ha).2
  | some a => exact Band.stable_exponent_le _ (k:=n+2) (by omega) ha

theorem exponent_limit (i : Option Stable.Index) {v : ℕ → ℝ} {A : ℝ}
    (pv : ∀ n, 0 ≤ v n) (hv : Tendsto v atTop (𝓝 A)) :
    Tendsto (fun n => (row i n).exponent (v n)) atTop (𝓝 (A^orderedAlpha i)) := by
  cases i with
  | none => exact Band.white_exponent _ pv hv
  | some a => exact Band.stable_exponent _ pv hv

theorem gap_bound (i : Option Stable.Index) (n : ℕ) {A B : ℝ} (hb : 0 ≤ B) (l : B ≤ A) :
    (row i n).gapExponent A B ∈ Icc 0 (A^orderedAlpha i) := by
  have h := ((row i n).gap_compensator (alpha_range i).1 hb l).1
  have h0 : 0 ≤ (row i n).exponent B := integral_nonneg (fun _ => Band.psi_pos _)
  exact ⟨integral_nonneg (fun _ => Band.psi_pos _), ((sub_nonneg.mp h).trans
    (sub_le_self _ h0)).trans (exponent_bound i n (hb.trans l))⟩

theorem gap_exponent_limit (i : Option Stable.Index) {v w : ℕ → ℝ} {A B : ℝ}
    (pw : ∀ n, 0 ≤ w n) (l : ∀ n, w n ≤ v n)
    (hv : Tendsto v atTop (𝓝 A)) (hw : Tendsto w atTop (𝓝 B)) :
    Tendsto (fun n => (row i n).gapExponent (v n) (w n)) atTop
      (𝓝 (A^orderedAlpha i - B^orderedAlpha i)) := by
  have t := (exponent_limit i (fun n => (pw n).trans (l n)) hv).sub (exponent_limit i pw hw)
  have e := ((row_scale i).mul (hv.pow 2)).mul_const (factor (orderedAlpha i))
  rw [zero_mul,zero_mul] at e
  have s := t.sub e
  rw [sub_zero] at s
  have b (n : ℕ) := (row i n).gap_compensator (alpha_range i).1 (pw n) (l n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le s t
    (fun n => sub_le_comm.mp (b n).2) (fun n => sub_nonneg.mp (b n).1)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.row_scale
#print axioms SHEUnified.L14Increment.exponent_limit
#print axioms SHEUnified.L14Increment.gap_bound
#print axioms SHEUnified.L14Increment.gap_exponent_limit

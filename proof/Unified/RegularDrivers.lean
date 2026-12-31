import Unified.RegularRecover
import Unified.RegularWhite
import Unified.RenewMild

/-! Instantiating the two moment estimates on the respective weak equations.
The Gaussian exponent uses the spacetime L² conclusion of mild identification.
The jump case uses only the original noise-power clock. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open HeatStart Shift.Endpoint
variable {D T : ℝ≥0} {x z ε δ H : ℝ} {n : ℕ}


open Stable
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {b : Stable.Index} {N : MarkedPRM b P F}


theorem white_values (h : WhiteEvolution W γ ξ X u) (D : ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ C, C < ∞ ∧ ValueBound P τ ξ X u D 2 2 (2/γ) C := by
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hq : 2 ≤ 2/γ := (le_div_iff₀ hγ).mpr (by linarith [h.admissible.2])
  obtain ⟨K,hK,hk⟩ := smooth_mass D (by norm_num : (1:ℝ) ≤ 2) le_rfl
  refine ⟨_,whiteConstant_finite hq hK,?_⟩
  intro T hT ε he x
  have ht := lt_add_of_pos_right (T:ℝ) he.1
  have hx := white_smoothed_estimate h T ht x hτ rfl one_pos hK (hk T hT ε he x)
  simpa only [smoothWeight,div_one,add_sub_cancel_left] using hx

theorem white_increments (h : WhiteEvolution W γ ξ X u) (hD : 0 < D)
    (hH : 0 < H) (hH' : H < min 1 ((3-2)/2))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ E, E < ∞ ∧ IncrementBound P τ ξ X u D 2 2 (2/γ) H E := by
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hq : 2 ≤ 2/γ := (le_div_iff₀ hγ).mpr (by linarith [h.admissible.2])
  obtain ⟨K,hK,hk⟩ := delta_mass hD (by norm_num : (1:ℝ) < 2) hH hH'
  refine ⟨_,whiteConstant_finite hq hK,?_⟩
  intro x z ε hd he
  have ht := lt_add_of_pos_right (D:ℝ) he.1
  have hx := white_smoothed_sub_estimate h D ht x z hτ rfl (Real.rpow_pos_of_pos hd.1 H)
    hK (hk x z ε hd.1 he)
  simpa only [deltaWeight,add_sub_cancel_left] using hx

theorem jump_values (h : JumpEvolution N γ ξ X u) (D : ℝ≥0) (hq : 1 ≤ q) (hqa : q < b.val)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ C, C < ∞ ∧ ValueBound P τ ξ X u D b.val (b.val*γ) q C := by
  refine ⟨_,jumpConstant_finite b q,?_⟩
  intro T _ ε he x
  have hx := jump_smoothed_estimate h T (lt_add_of_pos_right (T:ℝ) he.1) x hτ hq hqa one_pos
  simpa only [smoothWeight,div_one,add_sub_cancel_left] using hx

theorem jump_increments (h : JumpEvolution N γ ξ X u) (D : ℝ≥0) (H : ℝ)
    (hq : 1 ≤ q) (hqa : q < b.val) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∃ E, E < ∞ ∧ IncrementBound P τ ξ X u D b.val (b.val*γ) q H E := by
  refine ⟨_,jumpConstant_finite b q,?_⟩
  intro x z ε hd he
  have ht := lt_add_of_pos_right (D:ℝ) he.1
  have hx := jump_smoothed_sub_estimate h D ht x z hτ hq hqa (Real.rpow_pos_of_pos hd.1 H)
  simpa only [deltaWeight,add_sub_cancel_left] using hx

theorem square_budget (h : WhiteEvolution W γ ξ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u 2 ω p ∂spaceTime T) < ∞ := by
  have hi : ∀ᵐ ω ∂P, ∀ n : ℕ, MemLp (Conv.field n u ω) 2 volume :=
    ae_all_iff.mpr fun n => (h.mild n).choose_spec.2.mono fun _ hw => hw.1
  filter_upwards [hi] with ω hw T
  have hm : MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2 (spaceTime T) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (T : ℝ)
    rw [Conv.spaceTime_eq]
    refine ((hw n).restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    apply indicator_of_mem
    exact ⟨hp.1,hp.2.trans (by simpa using hn.le)⟩
  have hf := hm.integrable_sq.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hf
  simpa [power, ENNReal.rpow_two] using hf

end Unified.Regular

import L40E.Output
import L43.Profile
import SHEUnified.R2.StableSources

/-! Literal data types used by the free stable and white equations.
No hypotheses on the integrability of a random initial mass are needed. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43.FiniteTable
open Unified Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1400000
local notation "Time" => WithTop ℝ≥0
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {n : ℕ} {T l h s : ℝ≥0} {P : Measure Ω}
  {φ : ℝ → ℝ} {B : ℝ}

open Unified.Theory11.BandClosure

theorem free_pulse (T : ℝ≥0) (r : Time) (μ : FM) :
    pulse freeHeat T r μ =
      if r ≤ (T : Time) then measureOutput T r.untopA μ else 0 := by
  by_cases he : r = ⊤
  · subst r
    rw [pulse,ite_eq_left rfl,ite_eq_right (WithTop.coe_lt_top T).not_ge]
  rw [pulse,ite_eq_right he]
  by_cases ht : r ≤ (T : Time)
  · rw [ite_eq_left ht]
    rfl
  rw [ite_eq_right ht]
  have hl : T < r.untopA := by
    have eq : (r.untopA : Time) = r := by
      rw [WithTop.untopA_eq_untop he,WithTop.coe_untop]
    exact WithTop.coe_lt_coe.mp ((lt_of_not_ge ht).trans_eq eq.symm)
  have hz (y : ℝ) : Conv.atom T r.untopA y = 0 := by
    apply Lp.ext
    filter_upwards [Conv.atom_ae T r.untopA y,
      Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp h0
    rw [hp,h0,Pi.zero_apply]
    exact ite_eq_right fun h => (NNReal.coe_lt_coe.mpr hl).not_gt (h.1.trans h.2)
  change (∫ y, Conv.atom T r.untopA y ∂μ.toMeasure) = 0
  simp only [hz,integral_zero]

theorem free_output (T : ℝ≥0) (ξ : Ω → FM) (I : Inserts F n) (ω : Ω) :
    output freeHeat I ξ T ω = Conv.init T (ξ ω) + insertOutput T I ω := by
  have h0 := free_pulse T ((0:ℝ≥0) : Time) (ξ ω)
  rw [ite_eq_left (WithTop.coe_le_coe.mpr (show (0:ℝ≥0) ≤ T from bot_le)),untop] at h0
  have eq : pulse freeHeat T 0 (ξ ω) = Conv.init T (ξ ω) := h0
  rw [output,eq,insertOutput]
  exact congrArg (Conv.init T (ξ ω) + ·)
    (Finset.sum_congr rfl fun i _ => free_pulse T (I.time i ω) (I.mass i ω))

theorem projected_output (hl : l ≤ T) (ξ : Ω → FM) (I : Inserts F n) (ω : Ω) (x : Space) :
    ⟪x-past l x,output freeHeat I ξ T ω⟫ =
      insertStart l (heatTest l) ξ I (restartTest T l x) ω +
        ⟪x,insertOutput T (afterInserts l I) ω⟫ := by
  rw [free_output]
  exact projected hl ξ I ω x

theorem relative_output (hs : s ≤ h) {Y : Ω → FM} (hY : Measurable[F l] Y)
    (I : Inserts F n) (ω : Ω) :
    move l (insertOutput (l+s) (restartList l hY I) ω) =
      output freeHeat (window l h I) Y s ω := by
  rw [free_output]
  exact restart_output hs hY I ω

theorem given_read (T : ℝ≥0) (ξ : Ω → FM) (I : Inserts F n) (s : ℝ≥0) :
    givenStart (T := T) none ξ (.inserted .empty I) s =
      insertStart s (heatTest s) ξ I := rfl

theorem given_field (T : ℝ≥0) (ξ : Ω → FM) (I : Inserts F n) :
    givenField (T := T) none ξ (.inserted .empty I) =
      beforeInput I (startFlow ξ) impulseFlow := by
  have e : insertedKernel none = impulseFlow := by
    funext r μ p
    exact free_start_kernel μ _ _
  have a : givenField (F := F) (T := T) none ξ .empty = startFlow ξ := by
    funext ω p
    exact free_start_kernel _ _ _
  rw [givenField,a,e]

/-- Absolute restartList and translated window agree for every positive
relative field time. Inputs at that time are omitted even if they coincide. -/
theorem relative_field (hp : 0 < s) (hs : s ≤ h) {Y : Ω → FM}
    (hY : Measurable[F l] Y) (I : Inserts F n) (ω : Ω) (x : ℝ) :
    givenField (T := T) none 0 (.inserted .empty (restartList l hY I)) ω (tr l (s,x)) =
      givenField (T := h) none Y (.inserted .empty (window l h I)) ω (s,x) := by
  rw [given_field,given_field,← field l hs Y I ω x]
  have ht : (tr (l:ℝ) ((s:ℝ),x)).1.toNNReal = l+s := by
    change ((l : ℝ)+(s : ℝ)).toNNReal = l+s
    rw [← NNReal.coe_add,Real.toNNReal_coe]
  have hlt : (l : Time) < ((l+s : ℝ≥0) : Time) :=
    WithTop.coe_lt_coe.mpr (lt_add_of_pos_right l hp)
  have hz : startFlow (0 : Ω → FM) ω (tr l (s,x)) = 0 := by
    simp [startFlow,HeatStart.evolve]
  simp only [beforeInput,ht,hz,zero_add,restartList,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,ite_eq_left hlt,impulseFlow,untop,afterInserts]

end Unified.Theory11.Restart43.FiniteTable

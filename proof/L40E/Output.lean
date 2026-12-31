import L40E.Read
import SHEUnified.R2.InsertOutput
import SHEUnified.R2.RestartAtom
import L43.Projection

/-! The Hilbert input and the strict pointwise field for a finite table.
All assertions here are deterministic identities for each sample point. -/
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

theorem projected_insert (hl : l ≤ T) (I : Inserts F n) (ω : Ω) (x : Space) :
    ⟪x-past l x,insertOutput T I ω⟫ =
      impulseRead l I (impulseTest (heatTest l (restartTest T l x))) ω +
        ⟪x,insertOutput T (afterInserts l I) ω⟫ := by
  rw [insert_output_read,insert_output_read]
  refine cut_impulse_value I ω hl
    (f := fun z => ⟪x-past l x,Conv.atom T z.1 z.2⟫)
    (g := heatTest l (restartTest T l x))
    (k := fun z => ⟪x,Conv.atom T z.1 z.2⟫) ?_ ?_
  · intro z hz
    exact restart_test_value T l z.1 hz x z.2
  intro z hz
  rw [inner_sub_left,past_inner,future_start_projection T l z.1 hz.le,inner_zero_right,sub_zero]

/-- The projected input has exactly the scalar data used at the cut by
the full state formula, plus the original strictly later table. -/
theorem projected (hl : l ≤ T) (ξ : Ω → FM) (I : Inserts F n) (ω : Ω) (x : Space) :
    ⟪x-past l x,Conv.init T (ξ ω) + insertOutput T I ω⟫ =
      insertStart l (heatTest l) ξ I (restartTest T l x) ω +
        ⟪x,insertOutput T (afterInserts l I) ω⟫ := by
  rw [inner_add_right,initial_pair,projected_insert hl,← add_assoc]
  rfl

theorem move_measure (l t s : ℝ≥0) (μ : FM) :
    move l (measureOutput (l+s) (l+t) μ) = measureOutput s t μ := by
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← move_inner,measure_output_read,measure_output_read]
  apply integral_congr_ae
  filter_upwards with y
  rw [move_inner,move_atom]

theorem move_after (l : ℝ≥0) (hs : s ≤ h) (I : Inserts F n) (ω : Ω) :
    move l (insertOutput (l+s) (afterInserts l I) ω) =
      insertOutput s (window l h I) ω := by
  let f := fun (r : Time) (μ : FM) => move l (if r ≤ ((l+s : ℝ≥0) : Time)
    then measureOutput (l+s) r.untopA μ else 0)
  let g := fun (r : Time) (μ : FM) => if r ≤ (s : Time)
    then measureOutput s r.untopA μ else 0
  rw [insertOutput,map_sum]
  refine after_sum l h I ω f g ?_ ?_ ?_ ?_
  · intro r
    simp [f,measureOutput]
  · intro r hr μ
    have le := WithTop.coe_le_coe.mpr (add_le_add_right hs l)
    simp only [f,ite_eq_right (le.trans_lt hr).not_ge,map_zero]
  · intro μ
    exact ite_eq_right (WithTop.coe_lt_top s).not_ge
  intro t _ _ μ
  by_cases ht : t ≤ s
  · simp only [f,g,WithTop.coe_le_coe,add_le_add_iff_left,ite_eq_left ht,untop,move_measure]
  simp only [f,g,WithTop.coe_le_coe,add_le_add_iff_left,ite_eq_right ht,map_zero]

/-- Supply Y = Y l, the post-noise, post-insertion state, only once. -/
theorem moved (l : ℝ≥0) (hs : s ≤ h) (Y : Ω → FM) (I : Inserts F n) (ω : Ω) :
    move l (measureOutput (l+s) l (Y ω) + insertOutput (l+s) (afterInserts l I) ω) =
      Conv.init s (Y ω) + insertOutput s (window l h I) ω := by
  have eq := move_measure l 0 s (Y ω)
  rw [add_zero] at eq
  rw [map_add,eq,move_after l hs]
  rfl

theorem restart_output (hs : s ≤ h) {Y : Ω → FM} (hY : Measurable[F l] Y)
    (I : Inserts F n) (ω : Ω) :
    move l (insertOutput (l+s) (restartList l hY I) ω) =
      Conv.init s (Y ω) + insertOutput s (window l h I) ω := by
  have he : insertOutput (l+s) (restartList l hY I) ω =
      measureOutput (l+s) l (Y ω) + insertOutput (l+s) (afterInserts l I) ω := by
    have hl := WithTop.coe_le_coe.mpr (show l ≤ l+s from le_self_add)
    simp only [insertOutput,Fin.sum_univ_succ,restartList,Fin.cons_zero,Fin.cons_succ,
      ite_eq_left hl,untop,afterInserts]
    rfl
  rw [he]
  exact moved l hs Y I ω

/-- Direct equality of the pre-insertion deterministic field, including
at the translated insertion times themselves. -/
theorem field (l : ℝ≥0) (hs : s ≤ h) (Y : Ω → FM) (I : Inserts F n) (ω : Ω) (x : ℝ) :
    beforeInput (afterInserts l I)
        (fun w p => HeatStart.evolve (Y w) (p.1-l) p.2) impulseFlow ω (tr l (s,x)) =
      beforeInput (window l h I) (startFlow Y) impulseFlow ω (s,x) := by
  let f := fun (r : Time) (μ : FM) => if r < ((l+s : ℝ≥0) : Time)
    then HeatStart.evolve μ (((l+s : ℝ≥0) : ℝ)-r.untopA) x else 0
  let g := fun (r : Time) (μ : FM) => if r < (s : Time)
    then HeatStart.evolve μ ((s : ℝ)-r.untopA) x else 0
  have eq : (∑ i, f ((afterInserts l I).time i ω) ((afterInserts l I).mass i ω)) =
      ∑ i, g ((window l h I).time i ω) ((window l h I).mass i ω) := by
    refine after_sum l h I ω f g ?_ ?_ ?_ ?_
    · intro r
      simp [f,HeatStart.evolve]
    · intro r hr μ
      have le := WithTop.coe_le_coe.mpr (add_le_add_right hs l)
      exact ite_eq_right (le.trans_lt hr).not_gt
    · intro μ
      exact ite_eq_right (not_lt_of_ge le_top)
    intro t _ _ μ
    simp only [f,g,WithTop.coe_lt_coe,add_lt_add_iff_left,untop,NNReal.coe_add,
      add_sub_add_left_eq_sub]
  have et : tr (l:ℝ) ((s:ℝ),x) = (((l+s : ℝ≥0) : ℝ),x) := by
    simp [tr]
  rw [et]
  simp only [beforeInput,startFlow,impulseFlow,Real.toNNReal_coe]
  rw [show (((l+s : ℝ≥0) : ℝ)-(l : ℝ)) = s by simp]
  exact congrArg (HeatStart.evolve (Y ω) s x + ·) eq

end Unified.Theory11.Restart43.FiniteTable

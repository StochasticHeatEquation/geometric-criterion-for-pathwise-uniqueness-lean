import Unified.DotTakeover.Ancestor.BiasedCutTail
import Unified.DotTakeover.Ancestor.PhysicalGrid

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.TerminalInterval
open Unified.Local17.Physical (powerIndex)
open SHEUnified.Group12.Count (miss count weighted_high_count)
open scoped NNReal ENNReal
namespace Unified.AncestorGridTail
universe v

/-- A single positive polynomial majorant for the two physical conditional
    reads. Its choice precedes the filtered space, coupling, fixed coefficient,
    mass, grid size, time and center. These are exactly the inputs used by
    SHEUnified.Group12.Count.weighted_high_count. -/
theorem grid_bounds {α γ l : ℝ} (a : RootAux.Admissible α γ)
    (hl : 1 < l) (hl' : l < (2:ℝ)^(powerIndex α γ)) :
    ∃ A : ℝ → ℝ, (∀ p, 0 < p → 0 < A p) ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Q := Bias.law P (ratio X Y δ) 2
      IsProbabilityMeasure Q ∧
      (∀ i, 3 ≤ i → i ≤ N → Measurable[G F t i] (U Y t y k i)) ∧
      (∀ i, 3 ≤ i → i ≤ N → 0 ≤ᵐ[Q] U Y t y k i) ∧
      Integrable (W Y t y k N) Q ∧ 0 ≤ᵐ[Q] W Y t y k N ∧
      (∀ p : ℝ, 0 < p → ∀ i, 3 ≤ i → i < N →
        Q[miss l (U Y t y k i) (U Y t y k (i+1)) | G F t i] ≤ᵐ[Q]
          fun w => A p * (1 + U Y t y k i w)^(-p)) ∧
      (∀ p : ℝ, 0 < p → Q[W Y t y k N | G F t N] ≤ᵐ[Q]
          fun w => A p * (1 + U Y t y k N w)^(-p)) := by
  have checks (p : ℝ) : ∃ C : ℝ, 0 < C ∧ (0 < p → OrdinaryTail.{v} α γ l p C) := by
    by_cases hp : 0 < p
    · obtain ⟨C,hC,H⟩ := ordinary_tail.{v} a hl hl' hp
      exact ⟨C,hC,fun _ => H⟩
    · exact ⟨1,one_pos,fun h => (hp h).elim⟩
  choose C hC tail using checks
  obtain ⟨R,H⟩ := Actual35.uniform.{v} a.lower a.upper a.power a.sub
  refine ⟨fun p => max (C p) (R p),fun p _ => (hC p).trans_le (le_max_left _ _),?_⟩
  intro Ω m P hP F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N _hN k Q
  have ab := (weak_data (d:=d) (b:=b.scheme) yPath).adapted
  have lagN := (cut_lag ht N).trans_le ht'
  have start := init.trans (add_comm _ _)
  have last (p : ℝ) (hp : 0 < p) := physical_biased (d:=d) (b:=b) (lo:=lo) (hi:=hi)
    (H p hp).2 hδ π₀ start x yPath (cut t N) (lag N) (lag_pos N) lagN y
  have prob : IsProbabilityMeasure Q := (last 1 one_pos).1
  refine ⟨prob,fun i _ _ => U_meas ab t y k i,
    fun i _ _ => ae_of_all _ (U_nonneg Y t y k i),W_integrable ab t y k N Q,
    ae_of_all _ (fun _ => (Real.exp_pos _).le),?_,?_⟩
  · intro p hp i _ _
    obtain ⟨ν,hiν,hν⟩ := original_start (lo:=lo) (hi:=hi) hδ π₀ start
    rw [hiν] at x
    have hm : 0 < (ν.mass : ℝ) := hν.symm ▸ hδ
    have hstep : cut t i + lag (i+1) ≤ 2 := by
      rw [cut_step ht]
      exact (tsub_le_self : t - lag (i+1) ≤ t).trans ht'
    have est := (biased_miss (d:=d) (b:=b) (μ:=lo) (ν:=ν) a (tail p hp)
      (hC p) hp x yPath hm (lag_pos (i+1)) hstep y).2
    rw [hν,← lag_step,cut_step ht] at est
    apply est.trans
    exact ae_of_all _ fun w => mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (U_nonneg Y t y k i w)) _)
  · intro p hp
    have est := (last p hp).2
    rw [cut_lag ht] at est
    have eq : W Y t y k N = fun w => pay k (lag N) y (Y t w) := funext (W_pay Y t y k N)
    rw [eq]
    apply est.trans
    exact ae_of_all _ fun w => mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (U_nonneg Y t y k N w)) _)

/-- The admissible exponent always leaves an interval for the expansion factor. -/
theorem expansion {α γ : ℝ} (a : RootAux.Admissible α γ) :
    ∃ l : ℝ, 1 < l ∧ l < (2:ℝ) ^ powerIndex α γ := by
  have ha : 0 < α := zero_lt_one.trans a.lower
  have hg : 0 < α - α*γ := sub_pos.mpr (mul_lt_of_lt_one_right ha a.sub)
  have hk : 0 < powerIndex α γ :=
    div_pos (by linarith [a.upper] : 0 < 3-α) (mul_pos (by norm_num) hg)
  exact exists_between (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hk)

/-- Apply the original high-count theorem to the physical Y-grid and the
    terminal ball Laplace test under the same original time-2 tilt. -/
theorem weighted_actual {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {δ : ℝ}, 0 < δ → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = lo.toMeasure + ENNReal.ofReal δ • π₀ →
      ∀ {X Y : Paths.Process Ω} {u z : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y z →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      let k := powerIndex α γ
      let Q := Bias.law P (ratio X Y δ) 2
      (∫ w, {w | (N:ℝ)/8 < count C (U Y t y k) N w}.indicator (W Y t y k N) w ∂Q) ≤
        K * 2^N * Real.exp (-B*((N:ℝ)/8 - 1)) := by
  obtain ⟨l,hl,hl'⟩ := expansion a
  obtain ⟨A,_,go⟩ := grid_bounds.{v} a hl hl'
  obtain ⟨C,K,hC,hK,est⟩ := weighted_high_count.{v} hB hl A
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω m P hP F cp rc d b δ hδ π₀ hπ lo hi init X Y u z x yPath t ht ht' y N hN k Q
  obtain ⟨prob,hm,hu,iw,hw,tail,last⟩ := go (d:=d) (b:=b) (lo:=lo) (hi:=hi)
    hδ π₀ init x yPath t ht ht' y N hN
  have _ : IsProbabilityMeasure Q := prob
  exact est N hN Q (G F t) (U Y t y k) (W Y t y k N) hm hu iw hw tail last

end Unified.AncestorGridTail
end

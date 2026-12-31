import Unified.Laplace30.GridKernel

/-! The mesh can be tested only on disjoint cell profiles. Once a
pair of disjoint finite supports is fixed, every fine enough cell
misses one of them. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Mesh
open Unified.Laplace30.Lattice

universe u
set_option maxHeartbeats 1600000
variable {α γ L b : ℝ} {T : ℝ≥0} {r : Regularization α}
    {P : Terminal} {f : ℝ → ℝ}


theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,width]
  ring

theorem disjoint_supports {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite)
    (hd : Disjoint U V) :
    ∀ᶠ n in atTop, ∀ i : ℤ, Disjoint (cell n i) U ∨ Disjoint (cell n i) V := by
  have small : ∀ᶠ n in atTop, ∀ x ∈ U, ∀ y ∈ V, width n < |x-y| := by
    rw [eventually_all_finite hu]
    intro x hx
    rw [eventually_all_finite hv]
    intro y hy
    have ne : x ≠ y := fun eq => Set.disjoint_left.mp hd hx (eq.symm ▸ hy)
    exact width_zero.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr ne)))
  filter_upwards [small] with n hn
  intro i
  by_contra! bad
  obtain ⟨x,hx,hU⟩ := Set.not_disjoint_iff.mp bad.1
  obtain ⟨y,hy,hV⟩ := Set.not_disjoint_iff.mp bad.2
  have hxy := hn x hU y hV
  unfold cell at hx hy
  have h : |x-y| ≤ width n := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  exact (not_lt.mpr h) hxy

theorem starts_zero {U : Set ℝ} {μ : State} (hm : μ Uᶜ = 0) {n : ℕ} {i : ℤ}
    (hd : Disjoint (cell n i) U) : starts n μ i = 0 := by
  have hsub : cell n i ⊆ Uᶜ := fun _ hx hy => Set.disjoint_left.mp hd hx hy
  have e : μ (cell n i) = 0 := by
    apply le_antisymm _ bot_le
    apply le_trans _ hm.le
    rw [←ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact measure_mono hsub
  simp [starts,cells,e]

theorem separated_starts {U V : Set ℝ} (hu : U.Finite) (hv : V.Finite)
    (hd : Disjoint U V) {μ ν : State} (hm : μ Uᶜ = 0) (hn : ν Vᶜ = 0) :
    ∀ᶠ n in atTop, ∀ i : ℤ, starts n μ i = 0 ∨ starts n ν i = 0 := by
  filter_upwards [disjoint_supports hu hv hd] with n hg
  exact fun i => (hg i).imp (starts_zero hm) (starts_zero hn)

end Unified.Laplace30.Mesh

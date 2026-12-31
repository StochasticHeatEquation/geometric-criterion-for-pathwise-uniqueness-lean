import Unified.RenewDensity
import Unified.RenewGrid

/-! Closed-set containment along upper grids as a sufficient condition for
a continuous density at a prescribed delay. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Paths

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {t : ℝ≥0}

def GridContainment (P : Measure Ω) (X : Process Ω) (τ : Ω → ℝ≥0) (t : ℝ≥0) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (FiniteMeasure ℝ), IsClosed K ∧ K ⊆ regularMeasures ∧
    ∀ᶠ n in atTop, P {ω | X (up τ n ω + t) ω ∉ K} ≤ ε

/-- An outer-measure bound suffices. No measurability of the sets in the
approximating sequence is needed. -/
theorem grid_bad_bound (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    {K : Set (FiniteMeasure ℝ)} (hk : IsClosed K) {ε : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, P {ω | X (up τ n ω + t) ω ∉ K} ≤ ε) :
    P {ω | X (τ ω + t) ω ∉ K} ≤ ε := by
  let A (n : ℕ) := {ω | ∀ k ≥ n, X (up τ k ω + t) ω ∉ K}
  have hm : Monotone A := fun _ _ hmn _ hw k hk => hw k (hmn.trans hk)
  have hs : {ω | X (τ ω + t) ω ∉ K} ≤ᵐ[P] ⋃ n, A n := by
    filter_upwards [hc] with ω hω
    intro hω'
    have ht : Tendsto (fun n => up τ n ω + t) atTop (𝓝[≥] (τ ω + t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(up_limit τ ω).add_const t,
        Eventually.of_forall fun n => add_le_add_left (up_lo τ n ω) t⟩
    have hx := (continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous _)).tendsto.comp ht
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hx.eventually (hk.isOpen_compl.mem_nhds hω'))
    exact mem_iUnion.mpr ⟨n,hn⟩
  apply (measure_mono_ae hs).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨k,hk',hb⟩ := ((eventually_ge_atTop n).and h).exists
  exact (measure_mono (show A n ⊆ {ω | X (up τ k ω + t) ω ∉ K} from fun _ hw => hw k hk')).trans hb

theorem regular_of_grid (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hg : GridContainment P X τ t) :
    ∀ᵐ ω ∂P, X (τ ω + t) ω ∈ regularMeasures := by
  rw [ae_iff]
  by_contra hn
  obtain ⟨ε,hε,hlt⟩ := exists_between (pos_iff_ne_zero.mpr hn)
  obtain ⟨K,hk,hs,h⟩ := hg ε hε
  apply hlt.not_ge
  refine le_trans ?_ (grid_bad_bound hc hk h)
  exact measure_mono fun _ hw he => hw (hs he)

theorem RandomPaths.density_of_grid (h : RandomPaths P F α ξ X u)
    (hm : Measurable τ) (hg : GridContainment P X τ t) :
    ∃ v : Ω → ℝ → ℝ≥0, (∀ x, Measurable fun ω => v ω x) ∧
      ∀ᵐ ω ∂P, Continuous (v ω) ∧ (X (τ ω + t) ω : Measure ℝ) = densityMeasure (v ω) := by
  obtain ⟨Y,hy,he⟩ := path_version (fun s => (h.adapted s).mono (F.le _) le_rfl) h.cadlag
  refine ⟨fun ω => recoveredProfile (Y (τ ω+t) ω),fun x => (ContinuousMap.measurable_eval x).comp
    (measurable_recover.comp (hy.comp ((hm.add measurable_const).prodMk measurable_id))),?_⟩
  filter_upwards [regular_of_grid h.cadlag hg,he] with ω hw hew
  rw [← hew]
  exact ⟨(recoveredProfile _).continuous,recover_spec hw⟩

theorem RandomPaths.fixed_of_grid (h : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hg : ∀ t : ℝ≥0, 0 < t → GridContainment P X τ t) :
    Fixed (fun t ω => X (τ ω + t) ω) P :=
  fun t ht => h.density_of_grid ((Shift.initial_measurable hτ).mono ((filtration hτ).le _) le_rfl)
    (hg t ht)

theorem fixed_of_grid (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (h : PathData P F α μ X u) (hg : ∀ t : ℝ≥0, 0 < t → GridContainment P X τ t) :
    Fixed (fun t ω => X (τ ω + t) ω) P := by
  have hr : RandomPaths P F α (fun _ => μ) X u :=
    ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩
  exact hr.fixed_of_grid hτ hg

end Unified.Shift

import Unified.MildDual
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
open Unified.HeatStart Unified.MildKernel SheTheorem ProbabilityTheory
open scoped BoundedContinuousFunction
variable {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {r : ℝ}

structure Source where
  g : ℝ × ℝ → ℝ
  cont : Continuous g
  supp : HasCompactSupport g

namespace Source
variable (G : Source)

def B := (G.supp.exists_bound_of_continuous G.cont).choose
theorem bound (s x : ℝ) : ‖G.g (s,x)‖ ≤ G.B :=
  (G.supp.exists_bound_of_continuous G.cont).choose_spec _
theorem pos : 0 ≤ G.B := (norm_nonneg _).trans (G.bound 0 0)

def slice (s : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (G.cont.comp
    (continuous_const.prodMk continuous_id)) G.B (G.bound s)

theorem slice_bound (s : ℝ) : ‖G.slice s‖ ≤ G.B :=
  (BoundedContinuousFunction.norm_le G.pos).mpr (G.bound s)

theorem slice_integrable (s : ℝ) : Integrable (G.slice s) := by
  apply (G.slice s).continuous.integrable_of_hasCompactSupport
  obtain ⟨K,hK,h⟩ := exists_compact_iff_hasCompactSupport.mpr G.supp
  apply exists_compact_iff_hasCompactSupport.mp
  refine ⟨Prod.snd '' K,hK.image continuous_snd,?_⟩
  intro x hx
  exact h _ (fun hh => hx ⟨(s,x),hh,rfl⟩)

theorem slice_cont : Continuous G.slice := by
  apply Metric.continuous_iff.mpr
  intro s ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (G.supp.uniformContinuous_of_continuous G.cont) _ (half_pos hε)
  refine ⟨δ,hδ,fun t ht => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro x
  exact (hd (a := (t,x)) (b := (s,x)) (by simpa [Prod.dist_eq] using ht)).le

def kernel (s : ℝ) : Test := backward s.toNNReal s (G.slice s)
def initial (s x : ℝ) := heat (G.slice s) s x
def potential (T : ℝ≥0) : Test := fun z => ∫ s in Ioc (0:ℝ) T, G.kernel s z
def start (T : ℝ≥0) (x : ℝ) := ∫ s in Ioc (0:ℝ) T, G.initial s x

theorem eval_heat (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    Continuous (fun s => heat (G.slice s) (f s) x) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated (F := fun t z => G.g (t, Real.sqrt (f t) * z + x))
    (bound := fun _ => G.B) (.of_forall fun t => (G.cont.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun _ => G.bound t _) (integrable_const _) ?_
  filter_upwards with z
  exact (G.cont.comp (continuous_id.prodMk (by fun_prop))).continuousAt

theorem kernel_right (z : ℝ≥0 × ℝ) (s : ℝ) (_hs : s ∈ Ioc (0:ℝ) T) :
    ContinuousWithinAt (fun r => G.kernel r z) (Ici s) s := by
  by_cases hz : 0 < z.1
  · by_cases hl : z.1 ≤ s.toNNReal
    · apply (G.eval_heat (fun t => t-z.1) (by fun_prop) z.2).continuousWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [kernel,backward,onTime,hz,hl.trans (Real.toNNReal_mono (show s ≤ t from ht))]
      · simp [kernel,backward,onTime,hz,hl]
    · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq
      · filter_upwards [(((continuous_real_toNNReal.continuousWithinAt (s := Ici s) (x := s)).tendsto).eventually
          (gt_mem_nhds (lt_of_not_ge hl)))] with t ht
        simp [kernel,backward,onTime,not_le.mpr (show t.toNNReal < z.1 from ht)]
      · simp [kernel,backward,onTime,hl]
  · simp [kernel,backward,onTime,hz]; exact continuousWithinAt_const

theorem initial_cont : Continuous (Function.uncurry G.initial) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine continuousAt_of_dominated (F := fun p : ℝ × ℝ => fun z =>
    G.g (p.1,Real.sqrt p.1 * z + p.2)) (bound := fun _ => G.B)
    (.of_forall fun p => (G.cont.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun p => ae_of_all _ fun _ => G.bound p.1 _) (integrable_const _) ?_
  filter_upwards with z
  exact (G.cont.comp (continuous_fst.prodMk (by fun_prop))).continuousAt

theorem initial_bound (s x : ℝ) : ‖G.initial s x‖ ≤ G.B :=
  (heat_bound _ _ _).trans (G.slice_bound s)

theorem initial_pair_cont (ν : FiniteMeasure ℝ) :
    Continuous (fun s => pair ν (G.initial s)) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated (F := G.initial) (bound := fun _ => G.B)
    (.of_forall fun t => (G.initial_cont.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ (G.initial_bound t)) (integrable_const _) ?_
  filter_upwards with x
  exact (G.eval_heat id continuous_id x).continuousAt

theorem start_eq (ν : FiniteMeasure ℝ) (T : ℝ≥0) :
    (∫ s in Ioc (0:ℝ) T, pair ν (G.initial s)) = pair ν (G.start T) := by
  have hi : Integrable (Function.uncurry G.initial)
      ((volume.restrict (Ioc (0:ℝ) T)).prod (ν : Measure ℝ)) :=
    (integrable_const G.B).mono' G.initial_cont.aestronglyMeasurable
      (ae_of_all _ fun p => G.initial_bound p.1 p.2)
  exact integral_integral_swap hi

end Source
end Unified.Mild

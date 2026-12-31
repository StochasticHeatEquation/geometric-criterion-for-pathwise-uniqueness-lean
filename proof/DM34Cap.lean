import DM34Path
import Unified.Theory11.Slab

/-! Start at zero on the original filtration. The square bound comes from
the constructive strong solution with deterministic finite initial vector. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {I : Finset ℤ} {L : Model I} {x : Theory11.State I}
    {Y : Ω → Theory11.Path I}

theorem start_zero (F : Filtration ℝ≥0 m) :
    IsStoppingTime F (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  simp

theorem capped [F.IsComplete P] [F.IsRightContinuous]
    (N : MarkedPRM a P F) (L : Model I) (T : ℝ≥0) (hK : 0 < K) (x : Theory11.State I) :
    ∃ Y, After L N (fun _ => 0) T K (fun _ => x) Y ∧ ∃ G, Covers P Y 0 T G := by
  obtain ⟨B⟩ := scheme_exists L a hK T
  obtain ⟨H,h⟩ := restart_family (τ := fun _ => 0) (start_zero F) B N
  obtain ⟨Y,_,strong,hy,_⟩ := h (fun _ => x) measurable_const
  have eq : original (fun _ => 0) Y = Y := by ext; simp [original]
  rw [eq] at hy
  exact ⟨Y,hy,(strong (integrable_const _)).size⟩

variable (h : After L N (fun _ => 0) T K (fun _ => x) Y)

theorem vector_meas (h : After L N (fun _ => 0) T K (fun _ => x) Y) :
    Measurable (fun z : ℝ≥0 × Ω => Y z.2 z.1) := by
  apply Measurable.of_eval
  intro i
  apply Unified.BridgeLimit.joint_of_right (I := fun t ω => Y ω t i)
  · intro t
    exact (measurable_pi_apply i).comp (((h.adapted t)).mono (F.le t) le_rfl)
  · intro ω t
    exact (continuous_apply i).continuousAt.comp_continuousWithinAt
      ((h.paths ω).isRightContinuous t)

include h in
theorem left_eq : ∀ᵐ s ∂clockMeasure, ∀ᵐ ω ∂P, pre (Y ω) s = Y ω s := by
  have hp := h.pred.mono (predictable_le_ambient F) le_rfl
  have he := measurableSet_eq_fun hp (vector_meas h)
  exact (Measure.ae_ae_comm (μ := clockMeasure) (ν := P)
    (p := fun s ω => pre (Y ω) s = Y ω s) he).mpr
    (ae_of_all _ fun ω => clock_pre (h.paths ω))

include h in
theorem positive [F.IsComplete P] [F.IsRightContinuous] (hK : 0 < K)
    (hx : 0 ≤ x) {u : ℝ≥0} (hu : u ≤ T) : ∀ᵐ ω ∂P, 0 ≤ Y ω u := by
  filter_upwards [after_order (τ := fun _ => 0) (start_zero F) hK h h] with ω hw
  exact (hw le_rfl u ⟨bot_le,by simpa⟩).2 hx

variable {g : Ω × Stable.Point → ℝ} {J : ℝ≥0 → Ω → ℝ}
theorem comp_square [F.IsComplete P] [F.IsRightContinuous] (hj : Compensated N g J)
    (hg : MemLp g 2 (P.prod (intensity a))) (t : ℝ≥0) :
    J t =ᵐ[P] N.process hj.predictable hg t := by
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  let R : Localization a P F g :=
    ⟨fun _ _ => ⊤,fun _ => ht,fun _ => stopped_memLp ht hg,
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  exact (hj.isIntegral.localized_eq hj.predictable R t).trans (N.localized_of_square _ _ _ _)

include h in
theorem square_site (hK : 0 < K) (size : ∃ G, Covers P Y 0 T G) (i : I)
    (hp : MarkedPredictable F (futureField L (fun _ => 0) T K i Y)) :
    MemLp (futureField L (fun _ => 0) T K i Y) 2 (P.prod (intensity a)) := by
  obtain ⟨G,hG⟩ := size
  have he : futureField L (fun _ => 0) T K i Y = Theory11.field L 0 T 0 K i Y := by
    ext z; simp [futureField,Theory11.field]
  rw [he] at hp ⊢
  exact cap_mem hK bot_le le_rfl i h.paths hp.measurable hG

end Unified.Laplace30.DualOrder.Mesh

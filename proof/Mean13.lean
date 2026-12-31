import Gate13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

structure Mean (μ : Measure Ω) (D : PathData Ω) (i : ℕ) (Y G : ℝ → Ω → ℝ) : Prop where
  init : Integrable (Y 0) μ
  term : ∀ t ∈ Ioc 0 D.T, Integrable (fun o => Y (min t (stop D i o)) o) μ
  int : Integrable (Function.uncurry (gate (stop D i) G)) (ST μ D.T)
  eq : ∀ t ∈ Ioc 0 D.T,
    (∫ o, Y (min t (stop D i o)) o ∂μ) - (∫ o, Y 0 o ∂μ) =
      ∫ o, (∫ s in Ioc 0 (min t (stop D i o)), G s o) ∂μ

open Unified.DotTakeover.ShapeTransform
open Unified.NGL in
theorem gaussian_mean [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    {W : WhiteNoise μ F} (S : Unified.Gaussian.Solution W γ ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a (2*γ) T o)
    (ha : 0 < a) (i : ℕ) {h c x₀ β : ℝ} (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/Real.sqrt 6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) (r : Fin 4) :
    Mean μ D i (fun t o => value (Bsharp x₀ β p) r c h k x (X t.toNNReal o))
      (fun t o => Unified.NGL.generator X u γ x₀ β p r c h k x (o,t)) := by
  let V := value (Bsharp x₀ β p) r c h k x
  let G := Unified.NGL.generator X u γ x₀ β p r c h k x
  have hj : 0 ≤ 2*γ := by linarith [S.admissible.1]
  have e (t : ℝ≥0) := gaussian_stopped_shape_generator S ha (Nat.succ_pos i)
    T t hh hc k x hx hβ p r
  have rep (t : ℝ) (ht : 0 ≤ t) :
      (fun o => V (X (endTime (shapeStop X u a (2*γ) (i+1) T t.toNNReal) t.toNNReal o) o))
        =ᵐ[μ] (fun o => V (X (min t (stop D i o)).toNNReal o)) := by
    filter_upwards [end_eq S.paths law ha hj i t.toNNReal] with o ho
    rw [Real.coe_toNNReal t ht] at ho
    rw [← ho,Real.toNNReal_coe]
  refine ⟨?_,fun t ht => (e t.toNNReal).1.congr (rep t ht.1.le),
    gate_int S.paths law ha hj i G (e T).2.2.1,?_⟩
  · simpa only [Real.toNNReal_zero] using (e T).2.1
  intro t ht
  have f := (e t.toNNReal).2.2.2.2
  dsimp only at f
  rw [integral_congr_ae (rep t ht.1.le)] at f
  simp only [Real.toNNReal_zero]
  refine f.trans (integral_congr_ae ?_)
  filter_upwards [end_eq S.paths law ha hj i t.toNNReal] with o ho
  rw [Real.coe_toNNReal t ht.1.le] at ho
  rw [ho]

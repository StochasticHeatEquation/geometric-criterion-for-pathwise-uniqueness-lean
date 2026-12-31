import Frame16
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable [IsProbabilityMeasure μ] {R b : ℝ}
    (s j₀ w b₀ f : Polynomial ℝ) (hj : j₀.eval 0 = 0)
local notation "dV" => boxVol μ D.T R a b
local notation "AA" => suiteOf s j₀ w b₀ f hj
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
variable [F.IsRightContinuous] [F.IsComplete μ]

open scoped ContDiff
variable {p : TXH → ℝ} {S₀ R₀ B₀ : ℝ}

theorem test_faces (sm : ContDiff ℝ ∞ p) (cp : HasCompactSupport p)
    (pos : ∀ q, 0 ≤ p q) (box : Interior p a b R S₀) :
    ∃ K, TestBox a b R S₀ (φ₀ p) (φh p) (φs p) (φx p) (φxx p) K := by
  obtain ⟨K,hk⟩ := cp.exists_bound_of_continuous sm.continuous
  have hk' (q : TXH) : |p q| ≤ K := by rw [← Real.norm_eq_abs];exact hk q
  have n : 0 ≤ K := (abs_nonneg _).trans (hk' 0)
  have diff := sm.differentiable (by simp)
  refine ⟨K,?_,?_,?_,fun t x h => pos (t,x,h),n,fun t x h => hk' (t,x,h),
    sm.continuous.measurable⟩
  · intro t x
    have c : Continuous (φh p t x) := (hsmooth p sm).continuous.comp
      (show Continuous (fun h : ℝ => (t,x,h)) by fun_prop)
    refine ⟨fun r _ => ?_, c.intervalIntegrable _ _,?_,?_⟩
    · exact ((diff _).comp r (show Differentiable ℝ (fun h : ℝ => (t,x,h)) by fun_prop).differentiableAt).hasDerivAt
    · exact (face_zeros (p:=p) (t:=t) (x:=x) (h:=a)
        (fun e => (lt_irrefl a) (box _ e).2.2.1)).1
    · exact (face_zeros (p:=p) (t:=t) (x:=x) (h:=b)
        (fun e => (lt_irrefl b) (box _ e).2.2.2)).1
  · intro t h
    have c : Continuous (fun x => φxx p t x h) := (xxsmooth p sm).continuous.comp
      (show Continuous (fun x : ℝ => (t,x,h)) by fun_prop)
    have l := face_zeros (p:=p) (t:=t) (x:= -R) (h:=h)
        (fun e => (lt_irrefl (-R)) (box _ e).2.1.1)
    have r := face_zeros (p:=p) (t:=t) (x:=R) (h:=h)
        (fun e => (lt_irrefl R) (box _ e).2.1.2)
    have m : Differentiable ℝ (fun x : ℝ => (t,x,h)) := by fun_prop
    refine ⟨fun x _ => ?_,fun x _ => ?_, c.intervalIntegrable _ _,l.1,r.1,l.2,r.2⟩
    · exact ((diff _).comp x m.differentiableAt).hasDerivAt
    · exact (((xsmooth p sm).differentiable (by simp) _).comp x m.differentiableAt).hasDerivAt
  · intro x h
    have c : Continuous (fun t => φs p t x h) := (tsmooth p sm).continuous.comp
      (show Continuous (fun t : ℝ => (t,x,h)) by fun_prop)
    refine ⟨fun t _ => ?_,?_,?_, c.integrableOn_Icc.mono_set Ioc_subset_Icc_self⟩
    · exact ((diff _).comp t (show Differentiable ℝ (fun z : ℝ => (z,x,h)) by fun_prop).differentiableAt).hasDerivAt
    · exact (face_zeros (p:=p) (t:=0) (x:=x) (h:=h)
        (fun e => (lt_irrefl 0) (box _ e).1.1)).1
    · exact (face_zeros (p:=p) (t:=S₀) (x:=x) (h:=h)
        (fun e => (lt_irrefl S₀) (box _ e).1.2)).1

import Rational8
import Combine8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

-- All four clocks and the state path are pulled back through the same sample.
structure PathData (Ω : Type*) [MeasurableSpace Ω] where
  m : Kernel (ℝ × Ω) ℝ
  T : ℝ
  hT : 0 ≤ T
  Z : Ω → ℝ → ℝ
  mass : Ω → ℝ → ℝ
  Aj : Ω → ℝ → ℝ
  A₂ : Ω → ℝ → ℝ
  mz : ∀ t, Measurable (fun outcome => Z outcome t)
  mm : ∀ t, Measurable (fun outcome => mass outcome t)
  mj : ∀ t, Measurable (fun outcome => Aj outcome t)
  m₂ : ∀ t, Measurable (fun outcome => A₂ outcome t)
  rz : ∀ outcome, ∀ t ∈ Ico 0 T, ContinuousWithinAt (Z outcome) (Ici t) t
  rm : ∀ outcome, ∀ t ∈ Ico 0 T, ContinuousWithinAt (mass outcome) (Ici t) t
  rj : ∀ outcome, ∀ t ∈ Ico 0 T, ContinuousWithinAt (Aj outcome) (Ici t) t
  r₂ : ∀ outcome, ∀ t ∈ Ico 0 T, ContinuousWithinAt (A₂ outcome) (Ici t) t

def windowFor (D : PathData Ω) (sample : X → Ω) (s h x : X → ℝ)
    (hp : ∀ u, 0 < h u) : Window X where
  s := s
  h := h
  x := x
  T := D.T
  hT := D.hT
  Z := D.Z ∘ sample
  mass := D.mass ∘ sample
  Aj := D.Aj ∘ sample
  A₂ := D.A₂ ∘ sample
  path u t := P.stateAt (D.m (t,sample u)) (h u) (x u) (hp u)

theorem path_readable (D : PathData Ω) [IsSFiniteKernel D.m] (sample : X → Ω)
    (s h x : X → ℝ) (hp : ∀ u, 0 < h u)
    (mo : Measurable sample) (ms : Measurable s) (mh : Measurable h) (mx : Measurable x) :
    let W := P.windowFor D sample s h x hp
    Readable W.now ∧ ∀ i, Measurable (W.τ i) ∧ Readable (W.stopped i) := by
  intro W
  have read (t : X → ℝ) (ht : Measurable t) : Readable (fun u => W.path u (t u)) :=
    P.readable_state (D.m.comap (fun u => (t u,sample u)) (ht.prodMk mo)) mh mx hp
  refine ⟨read s ms,?_⟩
  intro i
  have mt : Measurable (W.τ i) := clock_measurable W i
    (fun r => (D.mz r).comp mo) (fun r => (D.mm r).comp mo)
    (fun r => (D.mj r).comp mo) (fun r => (D.m₂ r).comp mo)
    (fun u t ht => alarm_right i _ _ _ _ t (D.rz (sample u) t ht)
      (D.rm (sample u) t ht) (D.rj (sample u) t ht) (D.r₂ (sample u) t ht))
  exact ⟨mt,read _ (ms.min mt)⟩

theorem path_good (D : PathData Ω) (sample : X → Ω) (s h x : X → ℝ)
    (hp : ∀ u, 0 < h u) (u : X) (ρ : ℝ → ℝ)
    (he : D.m (s u,sample u) = ac ρ) :
    (P.windowFor D sample s h x hp).now u = P.stateAt (ac ρ) (h u) (x u) (hp u) := by
  change P.stateAt (D.m (s u,sample u)) (h u) (x u) (hp u) = _
  rw [he]
#print axioms path_readable
#print axioms path_good
end Gen.Par
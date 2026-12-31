import FinitePassage.Terminal

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08 SHEUnified.K2.FilteredPlane
open SHEG14.V8 (Observed)
attribute [local instance] measure_borel measure_countable
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {δ : Index} {t : ℝ≥0}
    {X : ∀ n, Paths.Process (Ωn n)} {γ : ℝ} {k : ℕ → ℕ}

theorem gaussian_observed_terminal (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (N n)) :
    TerminalLaws Pn
      (fun n => physicalPath (N n) (atomic planeIndex (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      t (GaussianAt γ μ t) := by
  exact gaussian_lift_terminal N μ hp hk hg hg' ht
    (fun n => lift_atomic (hp n) (prm n))
    (fun n => (lift_atomic (hp n) (prm n)).carries μ .power (hp n) (white_range hg hg'))

theorem gaussian_observed_version (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (N n))
    (hx : ∀ n, Carries (Pn n) (X n)
      (physicalField (N n) (atomic planeIndex (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))) :
    TerminalLaws Pn X t (GaussianAt γ μ t) := by
  exact gaussian_lift_terminal N μ hp hk hg hg' ht
    (fun n => lift_atomic (hp n) (prm n)) hx

theorem gaussian_plane_terminal (A : ∀ n, Raw (Pn n) (Fn n) (k n))
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t) :
    TerminalLaws Pn
      (fun n => physicalPath (A n).points (atomic planeIndex (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))
      t (GaussianAt γ μ t) := by
  exact gaussian_lift_terminal (fun n => (A n).points) μ hp hk hg hg' ht
    (fun n => lift_plane (hp n) (A n))
    (fun n => (lift_plane (hp n) (A n)).carries μ .power (hp n) (white_range hg hg'))

theorem gaussian_plane_version (A : ∀ n, Raw (Pn n) (Fn n) (k n))
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (hx : ∀ n, Carries (Pn n) (X n)
      (physicalField (A n).points (atomic planeIndex (hp n)) μ (.power (α:=2)) (hp n) (white_range hg hg'))) :
    TerminalLaws Pn X t (GaussianAt γ μ t) := by
  exact gaussian_lift_terminal (fun n => (A n).points) μ hp hk hg hg' ht
    (fun n => lift_plane (hp n) (A n)) hx

theorem stable_retained_terminal (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Observed ((intensity δ).restrict
      (univ ×ˢ univ ×ˢ Icc (1/(k n:ℝ)) (k n:ℝ))) (Pn n) (Fn n) (N n)) :
    TerminalLaws Pn
      (fun n => physicalPath (N n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))
      t (StableAt δ γ μ t) := by
  exact stable_lift_terminal N μ hp hk hg hg' ht
    (fun n => lift_truncated δ (hp n) (prm n))
    (fun n => (lift_truncated δ (hp n) (prm n)).carries μ .power (hp n) (stable_range δ hg hg'))

theorem stable_retained_version (N : ∀ n, Ωn n → Measure Point)
    (μ : FiniteMeasure ℝ) (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    (prm : ∀ n, Observed ((intensity δ).restrict
      (univ ×ˢ univ ×ˢ Icc (1/(k n:ℝ)) (k n:ℝ))) (Pn n) (Fn n) (N n))
    (hx : ∀ n, Carries (Pn n) (X n)
      (physicalField (N n) (truncated δ (hp n)) μ (.power (α:=δ.val)) (hp n) (stable_range δ hg hg'))) :
    TerminalLaws Pn X t (StableAt δ γ μ t) := by
  exact stable_lift_terminal N μ hp hk hg hg' ht
    (fun n => lift_truncated δ (hp n) (prm n)) hx

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_observed_terminal
#print axioms SHEClosed.Actual.Passage.gaussian_observed_terminal
#check @SHEClosed.Actual.Passage.gaussian_observed_version
#print axioms SHEClosed.Actual.Passage.gaussian_observed_version
#check @SHEClosed.Actual.Passage.gaussian_plane_terminal
#print axioms SHEClosed.Actual.Passage.gaussian_plane_terminal
#check @SHEClosed.Actual.Passage.gaussian_plane_version
#print axioms SHEClosed.Actual.Passage.gaussian_plane_version
#check @SHEClosed.Actual.Passage.stable_retained_terminal
#print axioms SHEClosed.Actual.Passage.stable_retained_terminal
#check @SHEClosed.Actual.Passage.stable_retained_version
#print axioms SHEClosed.Actual.Passage.stable_retained_version

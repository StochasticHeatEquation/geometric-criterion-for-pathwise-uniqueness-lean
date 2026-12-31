import FinitePassage.Upper
import FinitePassage.GaussianAverage

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 Group17.StableArray
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

open SHEG14.V8 (Observed)
open SHEUnified.K2.FilteredPlane
theorem gaussian_lift_average (W : WhiteNoise P F) (N : ∀ n, Ωn n → Measure Point)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (l : ∀ n, Lift (Pn n) (Fn n) (N n) (atomic planeIndex (hp n)))
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω =>
      (path (physicalField (N n) (atomic planeIndex (hp n)) μ b (hp n) (white_range hg hg')) ω,
        originalSheet (N n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  choose Λ ml R hR G hc hr D π hd he using fun n => (l n).upper
  have h := law_on_extension law hd
  refine gaussian_stage_average W D hp hk b hg hg' hv hz (h.congr (fun n => ?_) EventuallyEq.rfl)
  filter_upwards [he n] with z hz'
  have hs := sheet_on_extension (N:=N n) (x:=π n z) (z:=z) (D n)
    (atomic planeIndex (hp n)) μ b (hp n) (white_range hg hg') hz'
  rw [atomic_intensity] at hs
  exact hs

theorem gaussian_physical_average (W : WhiteNoise P F) (N : ∀ n, Ωn n → Measure Point)
    (prm : ∀ n, Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (N n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω =>
      (path (physicalField (N n) (atomic planeIndex (hp n)) μ b (hp n) (white_range hg hg')) ω,
        originalSheet (N n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise :=
  gaussian_lift_average W N hp hk (fun n => lift_atomic (hp n) (prm n)) b hg hg' hv hz law

theorem gaussian_raw_average (W : WhiteNoise P F) (A : ∀ n, Raw (Pn n) (Fn n) (k n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω =>
      (path (physicalField (A n).points (atomic planeIndex (hp n)) μ b (hp n) (white_range hg hg')) ω,
        (A n).sheet ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  refine gaussian_lift_average W (fun n => (A n).points) hp hk
    (fun n => lift_plane (hp n) (A n)) b hg hg' hv hz (law.congr (fun n => ?_) EventuallyEq.rfl)
  obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling (hp n) (nativeLaw (A n) (hp n))
  obtain ⟨hm,hr⟩ := projection_marks (π:=Prod.fst) (R:=R) (N:=(A n).points) D (hp n) d e
  filter_upwards [hm] with ω hω
  refine Prod.ext rfl ?_
  exact (congrFun (nativeSheet_eq (A n)) ω).trans
    (original_agrees (k n) (A n).points (physicalRate (k n)) b γ
      (physicalField (A n).points (atomic planeIndex (hp n)) μ b (hp n) (white_range hg hg'))
      ω hω hr).1.symm

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_lift_average
#print axioms SHEClosed.Actual.Passage.gaussian_lift_average
#check @SHEClosed.Actual.Passage.gaussian_physical_average
#print axioms SHEClosed.Actual.Passage.gaussian_physical_average
#check @SHEClosed.Actual.Passage.gaussian_raw_average
#print axioms SHEClosed.Actual.Passage.gaussian_raw_average

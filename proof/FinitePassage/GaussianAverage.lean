import FinitePassage.FromWindow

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

open SHEUnified.K2.FilteredPlane

theorem gaussian_observed_average (W : WhiteNoise P F)
    (M : ∀ n, Ωn n → Measure Point)
    (prm : ∀ n, SHEG14.V8.Observed (SHEG14.Selected.rate (k n)) (Pn n) (Fn n) (M n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : FiniteTests Pn μ k M (fun n => physicalRate (k n)) b γ u)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,originalSheet (M n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨hw,hl⟩ := gaussian_observed_on_Q W M prm hp hk b hg hg' hu hx hv hz law
  refine ⟨hw,average_on_Q (Yn:=fun n => originalSheet (M n) (physicalRate (k n)))
    (A:=whiteSheet W) (J:=fun n => originalIntegral (k n) (M n) (physicalRate (k n)) b γ (u n))
    packWhite_cont hp hk h hu hx
    (fun n => (control_of_physical_law (hp n) (prm n).atom_law b h (hu n) (hx n)).1)
    eq hv hz (Or.inl ⟨rfl,W,hw,rfl⟩) ?_ hl⟩
  intro n g _
  obtain ⟨R,hR,D,d,e,_⟩ := physical_coupling (hp n) (prm n).atom_law
  obtain ⟨hm,hr⟩ := projection_marks (π:=Prod.fst) (R:=R) (N:=M n) D (hp n) d e
  filter_upwards [hm] with ω hω
  exact (original_agrees (k n) (M n) (physicalRate (k n)) b γ (u n) ω hω hr).2 g

theorem gaussian_plane_average (W : WhiteNoise P F)
    (D : ∀ n, Raw (Pn n) (Fn n) (k n))
    (hk0 : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : FiniteTests Pn μ k (fun n => (D n).points) (fun n => physicalRate (k n)) b γ u)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(D n).sheet ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v), Identity P μ v hw.noise := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨hw,hl⟩ := positive_native_on_Q W D hk0 hk b hg hg' hu hx hv hz law
  refine ⟨hw,average_on_Q (Yn:=fun n => (D n).sheet) (A:=whiteSheet W)
    (J:=fun n => nativeIntegral (D n) b γ (u n))
    packWhite_cont hk0 hk h hu hx
    (fun n => (nativeControl (D n) (hk0 n) b h (hu n) (hx n)).1)
    eq hv hz (Or.inl ⟨rfl,W,hw,rfl⟩) ?_ hl⟩
  intro n g hg₀
  exact Filter.EventuallyEq.of_eq (nativeIntegral_eq (D n) b γ (hu n) hg₀.1)

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.gaussian_observed_average
#print axioms SHEClosed.Actual.Passage.gaussian_observed_average
#check @SHEClosed.Actual.Passage.gaussian_plane_average
#print axioms SHEClosed.Actual.Passage.gaussian_plane_average

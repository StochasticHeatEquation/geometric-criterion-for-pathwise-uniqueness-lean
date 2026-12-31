import Unified.Local16.StrongUnique
import Unified.CoupleWhite
import Unified.CoupleJump

/- Lifting retains the original densities and the same realization of the driving
noise. These lemmas work on extensions and on joint conditional copies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
namespace Unified.Local16.Strong
open ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R : ℝ≥0} {a γ : ℝ} {μ : FiniteMeasure ℝ}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {d : Driver P F a} {c : Scheme a}

open Couple
variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
  {p : Δ → Ω}

omit [F.IsRightContinuous] [F.IsComplete P] [G.IsRightContinuous] [G.IsComplete Q]
  [IsProbabilityMeasure P] in
theorem weak_pull (hp : MeasurePreserving p Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (x : Paths.WeakData P F a μ X u) :
    Paths.WeakData Q G a μ (fun t z => X t (p z)) (fun t z => u t (p z)) where
  adapted t := (x.adapted t).comp (ha t)
  initial := hp.quasiMeasurePreserving.ae x.initial
  cadlag := hp.quasiMeasurePreserving.ae x.cadlag
  gaussian he := hp.quasiMeasurePreserving.ae (x.gaussian he)
  predictable := Measurable.comp x.predictable (pred_prod_lift ha)
  leftDensity := (hp.prod (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae
    x.leftDensity

set_option maxHeartbeats 600000 in
theorem white_pull {W : WhiteNoise P F} {V : WhiteNoise Q G} {b : Fixed 2}
    (hp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => W.value A (p z)) =ᵐ[Q] V.value A)
    (x : WhitePath W b.scheme γ μ X u) :
    WhitePath V b.scheme γ μ (fun t z => X t (p z)) (fun t z => u t (p z)) := by
  refine ⟨x.range,weak_pull hp ha x.data,fun f hf => ?_⟩
  obtain ⟨h0,hl,hw⟩ := x.equation f hf
  have h := Gaussian.predictable_integrand (amplitude_pred b.scheme γ x.data.predictable)
    (1:ℝ) (φ:=fun z => f z.2) (hf.1.continuous.measurable.comp measurable_snd)
  refine ⟨h0,white_local (H:=Gaussian.integrand 1 (amplitude b.scheme γ u) (fun z => f z.2)) hp hl,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hw,walsh_lift hp ha he h hl] with z hz heq t
  obtain ⟨h1,h2,h3,h4⟩ := hz t
  rw [heq t] at h4
  exact ⟨h1,h2,h3,h4⟩

omit [F.IsRightContinuous] in
theorem marked_pull {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {E : Stable.MarkedPRM δ Q G} {b : Fixed δ.val}
    (hp : MeasurePreserving p Q P) (ha : ∀ t, @Measurable Δ Ω (G t) (F t) p)
    (he : ∀ A, (fun z => D.count A (p z)) =ᵐ[Q] E.count A)
    (x : MarkedPath D b.scheme γ μ X u) :
    MarkedPath E b.scheme γ μ (fun t z => X t (p z)) (fun t z => u t (p z)) := by
  refine ⟨x.range,weak_pull hp ha x.data,fun f hf => ?_⟩
  obtain ⟨h0,I,j,hj⟩ := x.equation f hf
  exact ⟨h0,fun t z => I t (p z),compensated_lift hp ha he j,hp.quasiMeasurePreserving.ae hj⟩

end Unified.Local16.Strong

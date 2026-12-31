import Unified.DotTakeover.Survival.G19Laplace
import Unified.DotTakeover.Survival.G19CRetime

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

/-- The field u prices the noise. Its spatial mass need only dominate the state.
    In particular this does not identify an increment with a power solution. -/
structure PhysicalData (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (p : Parameters) : Prop where
  ad : Adapted F X
  pred : Paths.PredictableField F.predictable u
  path : ∀ (f : Probe) (r : ℝ),
    ∀ᵐ w ∂P, IsCadlag (fun s : ℝ≥0 => (f.flow (r-s)).test (X s w))
  mass : ∀ T : ℝ≥0, ∀ᵐ w ∂P, ∀ᵐ v ∂times T, ∀ A : Set ℝ, MeasurableSet A →
    (X v.toNNReal w).toMeasure.real A ≤ ∫ y in A, (u v.toNNReal w y : ℝ)
  source : ∀ (f : Probe) {r : ℝ} {T : ℝ≥0}, (T:ℝ) < r →
    Integrable (fun z : (ℝ × Ω) × ℝ => rateSpace u p f r z.1.1 z.1.2 z.2)
      ((joint P T).prod volume)
  integ : ∀ (f : Probe) {r : ℝ} {T : ℝ≥0}, (T:ℝ) < r →
    Integrable (Function.uncurry (obsRate X u p.a p.j f r)) (joint P T)
  meas : ∀ (f : Probe) (r : ℝ) (b s : ℝ≥0),
    Measurable[F s] (fun w => paid (fun v => obsRate X u p.a p.j f r v w) b s)
  bal : ∀ (f : Probe) {r : ℝ} {s t : ℝ≥0}, s ≤ t → (t:ℝ) < r →
    ∀ {B : Set Ω}, MeasurableSet[F s] B →
      (∫ w in B, (f.flow (r-t)).test (X t w) ∂P) =
      (∫ w in B, (f.flow (r-s)).test (X s w) ∂P) +
      ∫ w in B, (∫ v in Ioc (s:ℝ) (t:ℝ), obsRate X u p.a p.j f r v w) ∂P

theorem physical_power [F.IsComplete P] [F.IsRightContinuous]
    (h : Evolution p P F (fun _ => μ) X u) : PhysicalData P F X u p := by
  refine ⟨h.paths.adapted, h.paths.predictable,
    fun f r => h.paths.cadlag.mono fun _ hw => flow_cadlag f r hw,?_,
    fun f _ _ ht => source_integrable h f ht,
    fun f _ _ ht => obs_integrable h.paths (true_price h f ht),
    fun f r b s => obs_adapted h.paths p.j f r b s,
    fun f _ _ _ hst ht _ hb => drift_balance h.tilt h.paths (true_price h f ht) hst ht hb⟩
  intro T
  filter_upwards [Mild.current_density (h.paths.deterministic h.fixed) T] with w hw
  filter_upwards [hw] with s hs A mA
  exact (density_charge (field_section h.paths.predictable s.toNNReal w) hs mA).2.le

def flowReading (X : Paths.Process Ω) (f : Probe) (r : ℝ) (s : ℝ≥0) (w : Ω) :=
  (f.flow (r-s)).test (X s w)

def fee (X : Paths.Process Ω) (u : Paths.Field Ω) (p : Parameters) (f : Probe)
    (r : ℝ) (b s : ℝ≥0) (w : Ω) :=
  paid (fun v => obsRate X u p.a p.j f r v w) b s

theorem flow_integrable (h : PhysicalData P F X u p) (f : Probe) (r : ℝ) (s : ℝ≥0) :
    Integrable (flowReading X f r s) P :=
  Integrable.of_bound ((f.flow (r-s)).measurable.comp h.ad.measurable).aestronglyMeasurable
    1 (ae_of_all _ fun w => by
      unfold flowReading
      rw [Real.norm_of_nonneg ((f.flow _).positive _)]
      exact (f.flow _).bound _)

theorem physical_sub (b s : ℝ≥0) : volume.restrict (Ioc (b:ℝ) (s:ℝ)) ≤ times s :=
  Measure.restrict_mono (Ioc_subset_Ioc_left b.coe_nonneg) le_rfl

theorem actual_observation (h : PhysicalData P F X u p) (f : Probe)
    {V : ℝ≥0} (hV : (V:ℝ) < r) :
    AffineObservation P F (flowReading X f r) (obsRate X u p.a p.j f r) V :=
  ⟨fun s => (f.flow _).measurable.comp (h.ad s),h.path f r,flow_integrable h f r,
    fun _ _ => obs_nonneg ..,h.integ f hV,h.meas f r,
    fun {s t} hst ht {B} hb => h.bal f hst ((NNReal.coe_le_coe.mpr ht).trans_lt hV) hb⟩

def paidClock (X : Paths.Process Ω) (u : Paths.Field Ω) (p : Parameters) (f : Probe)
    (r l : ℝ) (b T : ℝ≥0) :=
  affineClock (obsRate X u p.a p.j f r) p.a l b T

theorem retimed_laplace (h : PhysicalData P F X u p) {b T S : ℝ≥0} (ht : 0 < T)
    (hl : 0 < l) (hr : (along b T S:ℝ) < r)
    {H : ℝ≥0 → Ω → ℝ}
    (matchH : ∀ s ≤ S, ∀ w, flowReading X f r (along b T s) w = Real.exp (-(l * H s w)))
    {E : Set Ω} (me : MeasurableSet[F b] E) :
    LaplaceTest (P.restrict E) H (paidClock X u p f r l b T) S l p.a :=
  affine_laplace (α := p.a) (b := b) (T := T) (S := S)
    (actual_observation h f hr) ht hl matchH me

end SHEUnified.Group19
end

#check @SHEUnified.Group19.PhysicalData
#print axioms SHEUnified.Group19.PhysicalData
#check @SHEUnified.Group19.physical_power
#print axioms SHEUnified.Group19.physical_power
#check @SHEUnified.Group19.flowReading
#print axioms SHEUnified.Group19.flowReading
#check @SHEUnified.Group19.fee
#print axioms SHEUnified.Group19.fee
#check @SHEUnified.Group19.flow_integrable
#print axioms SHEUnified.Group19.flow_integrable
#check @SHEUnified.Group19.physical_sub
#print axioms SHEUnified.Group19.physical_sub
#check @SHEUnified.Group19.actual_observation
#print axioms SHEUnified.Group19.actual_observation
#check @SHEUnified.Group19.paidClock
#print axioms SHEUnified.Group19.paidClock
#check @SHEUnified.Group19.retimed_laplace
#print axioms SHEUnified.Group19.retimed_laplace

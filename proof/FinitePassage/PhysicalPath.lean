import FinitePassage.Marginal

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 l}
    {a γ : ℝ} {δ : Index} {k : ℕ} {t : ℝ≥0}

/-- The deterministic finite algorithm applied directly to a retained
configuration. The history uses points strictly before the indicated time. -/
def beforeMark (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) (ν : Measure Point) (s : ℝ≥0) (x : ℝ) : ℝ≥0 :=
  (Driven.field (recipe L b hk r) μ (1/(k:ℝ)) (Driven.history k ν s) s x).toNNReal

def physicalField (N : Ω → Measure Point) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) : Paths.Field Ω :=
  fun s ω => beforeMark L μ b hk r (N ω) s

/-- The marked term uses all updates at s. The initial state is smoothed by 1/k. -/
def afterMark (L : Layer δ k) (μ : FiniteMeasure ℝ) (b : Scheme a)
    (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) (ν : Measure Point) (s : ℝ≥0) : FiniteMeasure ℝ :=
  if s = 0 then spread μ (by positivity : 0 < 1/(k:ℝ)) else
    post (beforeMark L μ b hk r ν s) ν (fun z =>
      (coefficient b γ k z.2.1 (beforeMark L μ b hk r ν z.1 z.2.1)).toReal *
        max z.2.2 0) s

def physicalPath (N : Ω → Measure Point) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) : Paths.Process Ω :=
  fun s ω => afterMark L μ b hk r (N ω) s

theorem physical_stage (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (hk : 0 < k) (r : γ ∈ Icc (0:ℝ) 1) :
    physicalField (Driven.observed D L) L μ b hk r = stage D L μ b hk r ∧
    physicalPath (Driven.observed D L) L μ b hk r = finitePath D L μ b hk r :=
  ⟨rfl,rfl⟩

/-- A path version only has to carry the time-space density class.
No value of the density is prescribed at an individual mark. -/
def Carries (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω) :=
  ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) ∧
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      (Function.leftLim (fun t => X t ω) s.toNNReal).toMeasure =
        Paths.densityMeasure (u s.toNNReal ω)

omit [IsProbabilityMeasure P] in
theorem Carries.eq {X Y : Paths.Process Ω} {u : Paths.Field Ω}
    (hx : Carries P X u) (hy : Carries P Y u) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  filter_upwards [hx,hy] with ω hX hY
  have he : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      Function.leftLim (fun t => X t ω) s.toNNReal =
      Function.leftLim (fun t => Y t ω) s.toNNReal := by
    filter_upwards [hX.2,hY.2] with s hs ht using
      FiniteMeasure.toMeasure_injective (hs.trans ht.symm)
  intro t
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hc : Continuous (fun μ : FiniteMeasure ℝ => ∫ x, f x ∂μ) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  exact le_antisymm (Paths.test_le_of_left_ae hX.1 hY.1 he hc t)
    (Paths.test_le_of_left_ae hY.1 hX.1 (he.mono fun _ e => e.symm) hc t)

omit [IsProbabilityMeasure P] in
theorem Carries.of_class {X : Paths.Process Ω} {u v : Paths.Field Ω}
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hx : Paths.RepresentsLeft P X u)
    (he : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      u s.toNNReal ω =ᵐ[volume] v s.toNNReal ω) :
    Carries P X v := by
  filter_upwards [hc,Measure.ae_ae_of_ae_prod hx,he] with ω h1 h2 h3
  refine ⟨h1,?_⟩
  filter_upwards [h2,h3] with s hs h
  refine hs.trans (withDensity_congr_ae ?_)
  filter_upwards [h] with x hx
  exact congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) hx

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.beforeMark
#print axioms SHEClosed.Actual.Passage.beforeMark
#check @SHEClosed.Actual.Passage.physicalField
#print axioms SHEClosed.Actual.Passage.physicalField
#check @SHEClosed.Actual.Passage.afterMark
#print axioms SHEClosed.Actual.Passage.afterMark
#check @SHEClosed.Actual.Passage.physicalPath
#print axioms SHEClosed.Actual.Passage.physicalPath
#check @SHEClosed.Actual.Passage.physical_stage
#print axioms SHEClosed.Actual.Passage.physical_stage
#check @SHEClosed.Actual.Passage.Carries
#print axioms SHEClosed.Actual.Passage.Carries
#check @SHEClosed.Actual.Passage.Carries.eq
#print axioms SHEClosed.Actual.Passage.Carries.eq
#check @SHEClosed.Actual.Passage.Carries.of_class
#print axioms SHEClosed.Actual.Passage.Carries.of_class

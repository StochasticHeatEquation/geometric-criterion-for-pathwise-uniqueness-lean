import PhysicalStrip27
import PhysicalSources27

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Physical27
open Unified.LinearInputs16 SHEUnified.R2
open SHEUnified.Group19.Killed

def active (firstSeg : Segment) (steps : List (ℝ≥0 × Segment)) (s : ℝ≥0) : Domain :=
  steps.foldl (fun A e => if e.1 ≤ s then e.2.domain else A) firstSeg.domain

namespace Flow
variable (K : Flow)
def scalar (A : Domain) (s : ℝ≥0) (p : Point) : ℝ :=
  if p.1 = (s:ℝ) then (spatialDomain A).indicator (fun _ => (1:ℝ)) p.2
  else if p.1 < (s:ℝ) then ∫ z, K.row p (s,z) else 0

theorem scalar_bound (A : Domain) (s : ℝ≥0) : KernelBound (K.scalar A s) := by
  have hm : Measurable (fun z : Point × ℝ => K.row z.1 ((s:ℝ),z.2)) :=
    K.joint.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have meas : Measurable (K.scalar A s) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((measurable_const.indicator (spatialDomain_meas A)).comp measurable_snd)
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable measurable_const)
  refine ⟨meas.stronglyMeasurable,1,zero_le_one,?_⟩
  intro p
  unfold scalar
  split
  · by_cases hp : p.2 ∈ spatialDomain A <;> simp [hp]
  split
  next h => exact K.mass_le h
  simp

theorem fixed_scalar (D : Domain) (hD : ValidDomain D) (s r : ℝ≥0) (hr : r ≤ s) (y : ℝ) :
    (fixed D hD).scalar D s (r,y) = stableTest D s (fun _ => 1) (r,y) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [canonical_test_zero]
    simp only [scalar,if_true]
  rw [canonical_test_analytic D hD h]
  have hr' := NNReal.coe_lt_coe.mpr h
  simp only [scalar,if_neg hr'.ne,if_pos hr',fixed,mul_one]

theorem fixed_vector (D : Domain) (hD : ValidDomain D) (T r : ℝ≥0) (y : ℝ) :
    (fixed D hD).vector T (r,y) = (stableHeat D).atom T r y := by
  apply Lp.ext
  filter_upwards [((fixed D hD).column_mem T (r,y)).coeFn_toLp,
    stable_atom_analytic D hD T r y] with q hk ha
  unfold vector
  rw [hk,ha]
  simp only [column,Real.toNNReal_coe,fixed]

def seed (A : Domain) (t : ℝ≥0) (μ : FiniteMeasure ℝ) (q : Point) : ℝ :=
  if (t:ℝ) < q.1 then ∫ y in spatialDomain A, K.row (t,y) q ∂μ.toMeasure else 0

def massSeed (A B : Domain) (t s : ℝ≥0) (μ : FiniteMeasure ℝ) : ℝ :=
  ∫ y in spatialDomain A, K.scalar B s (t,y) ∂μ.toMeasure

theorem fixed_seed (D : Domain) (hD : ValidDomain D) (t : ℝ≥0)
    (μ : FiniteMeasure ℝ) (q : Point) (ht : (t:ℝ) < q.1) :
    (fixed D hD).seed D t μ q =
      ∫ y in spatialDomain D, analyticKernel D (q.1-t) y q.2 ∂μ.toMeasure := by
  simp only [seed,if_pos ht,fixed]

theorem fixed_massSeed (D : Domain) (hD : ValidDomain D) (s t : ℝ≥0)
    (h : t ≤ s) (μ : FiniteMeasure ℝ) :
    (fixed D hD).massSeed D D t s μ =
      ∫ y in spatialDomain D, stableTest D s (fun _ => 1) (t,y) ∂μ.toMeasure := by
  exact integral_congr_ae (ae_of_all _ fun y => fixed_scalar D hD s t h y)

/-- Post-noise mass at the initial time is the mass of the restricted start.
    This includes all atoms inside the first open interval. -/
theorem massSeed_now (A : Domain) (t : ℝ≥0) (μ : FiniteMeasure ℝ) :
    K.massSeed A A t t μ = (μ.toMeasure (spatialDomain A)).toReal := by
  have he : K.massSeed A A t t μ = ∫ _ in spatialDomain A, (1:ℝ) ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ.toMeasure) (spatialDomain_meas A)] with y hy
    simp only [scalar,if_true,indicator_of_mem hy]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Measure.real] using he

end Flow

variable {Ω : Type*} {t T : ℝ≥0}
def dynamics (firstSeg : Segment) (steps : List (ℝ≥0 × Segment))
    (V : SHEUnified.Group19.Killed.Integral Ω (H t T)) (I : SHEUnified.Group19.Killed.Integral Ω ℝ) : Dynamics Ω t T where
  seed := (stages firstSeg steps).seed firstSeg.domain t
  massSeed s := (stages firstSeg steps).massSeed firstSeg.domain (active firstSeg steps s) t s
  seed_zero p := by simp [Flow.seed]
  mass_zero s := by simp [Flow.massSeed]
  kernel := (stages firstSeg steps).onStrip t T
  massKernel s := (stages firstSeg steps).scalar (active firstSeg steps s) s
  vector := V
  scalar := I

theorem bounded_kernels (firstSeg : Segment) (steps : List (ℝ≥0 × Segment))
    (V : SHEUnified.Group19.Killed.Integral Ω (H t T)) (I : SHEUnified.Group19.Killed.Integral Ω ℝ) :
    BoundedKernels (dynamics (t:=t) (T:=T) firstSeg steps V I) :=
  ⟨(stages firstSeg steps).onStrip_bound t T,
    fun s _ => (stages firstSeg steps).scalar_bound (active firstSeg steps s) s⟩

theorem physical_future [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {C : Set Ω} {Θ : Ω → Ω} {α : ℝ} {b : SHEUnified.Group19.Killed.Field Ω}
    (firstSeg : Segment) (steps : List (ℝ≥0 × Segment))
    (V : SHEUnified.Group19.Killed.Integral Ω (H t T)) (I : SHEUnified.Group19.Killed.Integral Ω ℝ)
    (ha : α ≤ 2) (hb : BoundedMultiplier F t T α b)
    (ir : IntegralRules (dynamics (t:=t) (T:=T) firstSeg steps V I) P F C Θ α) :
    Future (dynamics (t:=t) (T:=T) firstSeg steps V I) P F C Θ b :=
  future_of_rules ha (bounded_kernels firstSeg steps V I) hb ir

end Unified.Physical27

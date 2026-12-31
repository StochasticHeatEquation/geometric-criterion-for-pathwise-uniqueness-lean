import G19MarkedEnd

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16 SHEUnified.R2
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T l r s : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {A : Segment} {μ : Start Ω} {b u : Field Ω}
    {Xm Xp X : ℝ≥0 → Start Ω}

def ray (q : ℚ) := (Iic (q:ℝ)).indicator (fun _ => (1:ℝ))

def observe (A : Segment) (s : ℝ≥0) (q : ℚ) (p : Plane) : ℝ :=
  if p.1 = (s:ℝ) then (spatialDomain A.domain).indicator (ray q) p.2
  else if p.1 < (s:ℝ) then ∫ z, A.flow.row p (s,z) * ray q z else 0

theorem observe_canonical (A : Segment) (s : ℝ≥0) (q : ℚ) (r : ℝ≥0)
    (hr : r ≤ s) (y : ℝ) :
    observe A s q (r,y) = stableTest A.domain s (ray q) (r,y) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [canonical_test_zero]
    simp only [observe,if_true]
  rw [canonical_test_analytic A.domain (interval_valid A.lt) h]
  have hh := NNReal.coe_lt_coe.mpr h
  simp only [observe,if_neg hh.ne,if_pos hh,Segment.flow,Flow.fixed]

theorem observe_bound (A : Segment) (s : ℝ≥0) (q : ℚ) : KernelBound (observe A s q) := by
  have mf : Measurable (ray q) := measurable_const.indicator measurableSet_Iic
  have mk : Measurable (fun z : Plane × ℝ => A.flow.row z.1 ((s:ℝ),z.2) * ray q z.2) :=
    (A.flow.joint.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (mf.comp measurable_snd)
  have meas : Measurable (observe A s q) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((mf.indicator (spatialDomain_meas A.domain)).comp measurable_snd)
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        (mk.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable measurable_const)
  refine ⟨meas.stronglyMeasurable,1,zero_le_one,?_⟩
  intro p
  unfold observe
  split
  · by_cases h : p.2 ∈ spatialDomain A.domain <;> by_cases h' : p.2 ∈ Iic (q:ℝ) <;>
      simp [h,h',ray]
  split
  next h =>
    refine (norm_integral_le_of_norm_le
      (f:=fun z => A.flow.row p (s,z) * ray q z)
      (integrable_heatKernel_sub (sub_pos.mpr h) p.2) (ae_of_all _ fun z => ?_)).trans_eq
      (integral_heatKernel_sub (sub_pos.mpr h) p.2)
    by_cases hz : z ∈ Iic (q:ℝ)
    · rw [ray,indicator_of_mem hz,mul_one]
      exact A.flow.dom p (s,z) h
    simp only [ray,indicator_of_notMem hz,mul_zero,norm_zero]
    exact heatKernel_nonneg _ _
  simp

def cdf (μ : FiniteMeasure ℝ) (q : ℚ) := (μ.toMeasure (Iic (q:ℝ))).toReal

theorem cdf_eq {μ ν : FiniteMeasure ℝ} (e : ∀ q, cdf μ q = cdf ν q) : μ = ν := by
  apply Subtype.ext
  change μ.toMeasure = ν.toMeasure
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (n:ℝ))
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  · intro n
    exact mem_iUnion.mpr ⟨(n:ℚ),by simp⟩
  intro s hs
  obtain ⟨q,hq⟩ := mem_iUnion.mp hs
  rw [mem_singleton_iff.mp hq]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (e q)

abbrev Family (Ω E : Type*) := ℝ≥0 → ℝ≥0 → Graph Ω E
variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}

def initialRead (A : Segment) (t s : ℝ≥0) (q : ℚ) (μ : FiniteMeasure ℝ) :=
  ∫ y in spatialDomain A.domain, observe A s q (t,y) ∂μ.toMeasure

/-- One zero-source Dirichlet mild segment. In addition to its density
equation we only read the post-noise state on a countable determining
class. Each such test is taken up to s and uses its own null set. -/
structure Stage (A : Segment) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Family Ω Conv.Space) (S : Family Ω ℝ) (μ : Start Ω) (b u : Field Ω)
    (X : ℝ≥0 → Start Ω) : Prop where
  energy : good P F t T u
  field : ∃ M, V t T (asField (drive (A.flow.vector T) b u)) M ∧
    ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      read (timeWindow t T u) w p = A.flow.seed A.domain t (μ w) p + M T w p
  test : ∀ s ∈ Icc t T, ∀ q : ℚ, ∃ N, S t s (asField (drive (observe A s q) b u)) N ∧
    ∀ᵐ w ∂P, cdf (X s w) q = initialRead A t s q (μ w) + N s w

/-- Each enlargement restarts from the previous *measure*, not its mass. -/
def Evolves (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (V : Family Ω Conv.Space) (S : Family Ω ℝ) (T : ℝ≥0) (b : Field Ω)
    (X : ℝ≥0 → Start Ω) : ℝ≥0 → Segment → List (ℝ≥0 × Segment) → Start Ω → Prop
  | t,A,[],μ => t ≤ T ∧ ∃ u, Stage A P F t T V S μ b u X
  | t,A,(r,B)::L,μ => t ≤ r ∧ r ≤ T ∧ spatialDomain A.domain ⊆ spatialDomain B.domain ∧
      (∃ u, Stage A P F t r V S μ b u X) ∧ Evolves P F V S T b X r B L (X r)

def MassVersion (P : Measure Ω) (t T : ℝ≥0) (X : ℝ≥0 → Start Ω) (Y : Process Ω) :=
  ∀ s ∈ Icc t T, ∀ᵐ w ∂P, Y s w = ((X s w).toMeasure univ).toReal

end SHEUnified.Group19.Killed.Full
end

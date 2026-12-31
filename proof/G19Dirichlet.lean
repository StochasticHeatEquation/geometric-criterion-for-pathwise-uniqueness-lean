import G19Before

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16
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

variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}

open SHEUnified.R2

theorem observable (A : Segment) (s : ℝ≥0) (q : ℚ) (r : ℝ≥0) (y : ℝ) :
    observe A s q (r,y) = stableTest A.domain s (ray q) (r,y) := by
  rcases le_or_gt r s with h|h
  · exact observe_canonical A s q r h y
  have hh := NNReal.coe_lt_coe.mpr h
  simp [observe,hh.ne',hh.not_gt,Segment.domain,stableTest,Theory10.Window.test,h.ne',h.not_gt]

theorem canonical_atom (A : Segment) (T : ℝ≥0) (b u : Field Ω) :
    asField (drive (A.flow.vector T) b u) =
      fun s w y => (b s w y * u s w y) • (stableHeat A.domain).atom T s y := by
  funext s w y
  simp only [asField,drive,read,Real.toNNReal_coe]
  exact congrArg (fun X : Conv.Space => (b s w y * u s w y) • X)
    (Flow.fixed_vector A.domain (interval_valid A.lt) T s y)

theorem canonical_scalar (A : Segment) (s : ℝ≥0) (q : ℚ) (b u : Field Ω) :
    asField (drive (observe A s q) b u) =
      fun r w y => (b r w y * u r w y) * stableTest A.domain s (ray q) (r,y) := by
  funext r w y
  simp only [asField,drive,read,Real.toNNReal_coe,observable,smul_eq_mul]

theorem canonical_start (A : Segment) (t s : ℝ≥0) (q : ℚ) (μ : FiniteMeasure ℝ) :
    initialRead A t s q μ =
      ∫ y in spatialDomain A.domain, stableTest A.domain s (ray q) (t,y) ∂μ.toMeasure := by
  simp only [initialRead,observable]

/-- The raw equations of a single Dirichlet evolution with no source.
Only the active strip is read in the field equation. The test equations
use the canonical Wiener transitions, at test time s itself as well. -/
structure Dirichlet (A : Segment) (P : Measure Ω) (F : Filtration ℝ≥0 m) (t T : ℝ≥0)
    (V : Family Ω Conv.Space) (S : Family Ω ℝ) (μ : Start Ω) (b u : Field Ω)
    (X : ℝ≥0 → Start Ω) : Prop where
  energy : good P F t T u
  field : ∃ M, V t T (fun s w y => (b s w y * u s w y) • (stableHeat A.domain).atom T s y) M ∧
    ∀ᵐ w ∂P, ∀ᵐ p ∂strip t T, read u w p =
      (∫ y in spatialDomain A.domain, analyticKernel A.domain (p.1-t) y p.2 ∂(μ w).toMeasure)
        + M T w p
  test : ∀ s ∈ Icc t T, ∀ q : ℚ, ∃ N, S t s
      (fun r w y => (b r w y * u r w y) * stableTest A.domain s (ray q) (r,y)) N ∧
      ∀ᵐ w ∂P, ((X s w).toMeasure (Iic (q:ℝ))).toReal =
        (∫ y in spatialDomain A.domain, stableTest A.domain s (ray q) (t,y) ∂(μ w).toMeasure)
          + N s w

theorem dirichlet_stage (g : NoPast P V α F) (hb : BoundedMultiplier F t T α b)
    (h : Dirichlet A P F t T V S μ b u X) : Stage A P F t T V S μ b u X := by
  refine ⟨h.energy,?_,?_⟩
  · obtain ⟨M,hM,eq⟩ := h.field
    rw [← canonical_atom] at hM
    refine ⟨M,hM,?_⟩
    filter_upwards [eq,g A.flow t T b u M hb h.energy hM] with w hw he
    rw [strip_eq] at hw
    have ha := (ae_restrict_iff' (measurableSet_Ioc.preimage measurable_fst)).mp hw
    rw [Conv.spaceTime_eq] at he ⊢
    filter_upwards [he,ae_restrict_of_ae ha,
      ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hz hp hm
    have hpt : p.1 ≤ (T:ℝ) := hm.2
    by_cases ht : (t:ℝ) < p.1
    · have hs : p.1.toNNReal ∈ Ioc t T :=
        ⟨Real.lt_toNNReal_iff_coe_lt.mpr ht,Real.toNNReal_le_iff_le_coe.mpr hpt⟩
      have hseed := Flow.fixed_seed A.domain (interval_valid A.lt) t (μ w) p ht
      rw [show A.flow.seed A.domain t (μ w) p = _ from hseed]
      simpa only [read,timeWindow,ite_eq_left hs] using hp ⟨ht,hpt⟩
    have ht' := Real.toNNReal_le_iff_le_coe.mpr (le_of_not_gt ht)
    have hn : p.1.toNNReal ∉ Ioc t T := fun h' => ht'.not_gt h'.1
    simp only [read,timeWindow,ite_eq_right hn,Flow.seed,ite_eq_right ht,hz ht',zero_add]
  intro s hs q
  obtain ⟨N,hN,eq⟩ := h.test s hs q
  refine ⟨N,?_,?_⟩
  · rwa [canonical_scalar]
  simpa only [canonical_start,cdf] using eq

/-- The finite list is in chronological order. Each segment receives
the entire state of its predecessor at the cut, then restricts to its
starting domain inside the initial integral. -/
def Restarted (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (V : Family Ω Conv.Space) (S : Family Ω ℝ) (T : ℝ≥0) (b : Field Ω)
    (X : ℝ≥0 → Start Ω) : ℝ≥0 → Segment → List (ℝ≥0 × Segment) → Start Ω → Prop
  | t,A,[],μ => t ≤ T ∧ ∃ u, Dirichlet A P F t T V S μ b u X
  | t,A,(r,B)::L,μ => t ≤ r ∧ r ≤ T ∧ spatialDomain A.domain ⊆ spatialDomain B.domain ∧
      (∃ u, Dirichlet A P F t r V S μ b u X) ∧ Restarted P F V S T b X r B L (X r)

theorem Restarted.evolves {L : List (ℝ≥0 × Segment)}
    (g : NoPast P V α F) (hb : BoundedMultiplier F t T α b)
    (h : Restarted P F V S T b X t A L μ) :
    Evolves P F V S T b X t A L μ := by
  induction L generalizing t A μ with
  | nil =>
    rw [Restarted] at h
    rw [Evolves]
    obtain ⟨hT,u,hu⟩ := h
    exact ⟨hT,u,dirichlet_stage g hb hu⟩
  | cons x L ih =>
    obtain ⟨r,B⟩ := x
    rw [Restarted] at h
    rw [Evolves]
    obtain ⟨ht,hr,e,⟨u,hu⟩,hx⟩ := h
    exact ⟨ht,hr,e,⟨u,dirichlet_stage g (restrict_bound hb le_rfl hr) hu⟩,
      ih (restrict_bound hb ht le_rfl) hx⟩

end SHEUnified.Group19.Killed.Full
end

import Unified.Poisson
import Unified.Theory14.SourceCloud

/- Finite-window observations of the physical measure, with no extra count
process provided by the caller. -/
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Theory14.Source
open scoped ENNReal NNReal
noncomputable section
namespace SHEG14.V8

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} {μ : Measure Point} {N : Ω → Measure Point}

abbrev FutureSet (μ : Measure Point) (t : ℝ≥0) :=
  {B : Set Point // MeasurableSet B ∧ μ B ≠ ∞ ∧ ∀ z ∈ B, t < z.1}

@[instance_reducible] def observedFuture (μ : Measure Point) (N : Ω → Measure Point) (t : ℝ≥0) :
    MeasurableSpace Ω :=
  ⨆ B : FutureSet μ t, MeasurableSpace.comap (fun ω => N ω B.val) inferInstance

/-- The raw PRM conditions use only evaluations of the given random measure.
The future is the whole sigma field of joint observations. -/
structure Observed (μ : Measure Point) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (N : Ω → Measure Point) : Prop where
  eval : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B)
  poisson : ∀ B, MeasurableSet B → μ B ≠ ∞ →
    P.map (fun ω => N ω B) =
      (poissonMeasure (μ B).toNNReal).map (fun j : ℕ => (j : ℝ≥0∞))
  disjoint : ∀ (k : ℕ) (B : Fin k → Set Point), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) ≠ ∞) → Pairwise (fun i j => Disjoint (B i) (B j)) →
    iIndepFun (fun i ω => N ω (B i)) P
  past : ∀ t B, MeasurableSet B → μ B ≠ ∞ → (∀ z ∈ B, z.1 ≤ t) →
    Measurable[F t] (fun ω => N ω B)
  future : ∀ t, Indep (F t) (observedFuture μ N t) P

def countOn (N : Ω → Measure Point) (B : Set Point) (ω : Ω) : ℕ :=
  hit_embedding.invFun (N ω B)

namespace Observed
variable (h : Observed μ P F N) {B : Set Point}

include h in
theorem measurable (hB : MeasurableSet B) : Measurable (countOn N B) :=
  hit_embedding.measurable_invFun.comp (h.eval B hB)

include h in
theorem version (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    ∀ᵐ ω ∂P, N ω B = (countOn N B ω : ℝ≥0∞) := by
  apply ae_of_ae_map (h.eval B hB).aemeasurable
    (p:=fun x => x = (hit_embedding.invFun x : ℝ≥0∞))
  rw [h.poisson B hB hfin]
  change ∀ᵐ y ∂_, id y = ((fun j : ℕ => (j : ℝ≥0∞)) ∘ hit_embedding.invFun) y
  rw [ae_map_iff hit_embedding.measurable.aemeasurable
    (measurableSet_eq_fun measurable_id
      (hit_embedding.measurable.comp hit_embedding.measurable_invFun))]
  exact ae_of_all _ fun j => (congrArg (fun i : ℕ => (i : ℝ≥0∞))
    (hit_embedding.leftInverse_invFun j)).symm

include h in
theorem count_law (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    P.map (countOn N B) = poissonMeasure (μ B).toNNReal := by
  change P.map (hit_embedding.invFun ∘ (fun ω => N ω B)) = _
  rw [← Measure.map_map hit_embedding.measurable_invFun (h.eval B hB),h.poisson B hB hfin,
    Measure.map_map hit_embedding.measurable_invFun hit_embedding.measurable]
  have he : hit_embedding.invFun ∘ (fun j : ℕ => (j:ℝ≥0∞)) = id :=
    funext hit_embedding.leftInverse_invFun
  rw [he,Measure.map_id]

include h in
theorem count_disjoint (k : ℕ) (B : Fin k → Set Point) (hm : ∀ i, MeasurableSet (B i))
    (hf : ∀ i, μ (B i) ≠ ∞) (hd : Pairwise (fun i j => Disjoint (B i) (B j))) :
    iIndepFun (fun i => countOn N (B i)) P :=
  (h.disjoint k B hm hf hd).comp (fun _ => hit_embedding.invFun)
    (fun _ => hit_embedding.measurable_invFun)

include h in
theorem count_past (t : ℝ≥0) (hB : MeasurableSet B) (hf : μ B ≠ ∞)
    (hp : ∀ z ∈ B, z.1 ≤ t) : Measurable[F t] (countOn N B) :=
  hit_embedding.measurable_invFun.comp (h.past t B hB hf hp)

theorem count_future (N : Ω → Measure Point) (t : ℝ≥0) (hB : MeasurableSet B) (hf : μ B ≠ ∞)
    (hp : ∀ z ∈ B, t < z.1) :
    Measurable[observedFuture μ N t] (countOn N B) := by
  have he : Measurable[observedFuture μ N t] (fun ω => N ω B) :=
    Measurable.of_comap_le (le_iSup (fun A : FutureSet μ t =>
      MeasurableSpace.comap (fun ω => N ω A.val) inferInstance) ⟨B,hB,hf,hp⟩)
  exact hit_embedding.measurable_invFun.comp he

/-- The marked driver has exactly the input random measure. -/
def fullDriver (g : Observed (intensity a) P F N) : MarkedPRM a P F where
  N := N
  eval := g.eval
  count A := countOn N A.carrier
  measurable A := g.measurable A.measurable
  version A := g.version A.measurable A.finite
  law A := g.count_law A.measurable A.finite
  disjoint k A hd := g.count_disjoint k (fun i => (A i).carrier)
    (fun i => (A i).measurable) (fun i => (A i).finite) hd
  past t A ht := g.count_past t A.measurable A.finite ht
  future t := indep_of_indep_of_le_right (g.future t)
    (iSup_le fun A => (count_future N t A.val.measurable A.val.finite A.property).comap_le)

theorem full_measure (g : Observed (intensity a) P F N) : g.fullDriver.N = N := rfl

end Observed
end SHEG14.V8

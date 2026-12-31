import Unified.DotTakeover.G04Laplace.G04WeightedPrefixR3
import Unified.DotTakeover.G04Laplace.G04WeightedMeasR5
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

theorem weightedClock_integral (η : Measure (ℝ × ℝ)) (R : ℝ)
    (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) (hg : Measurable g)
    (r s : ℝ≥0) :
    (∫ p in Ioc (r:ℝ) s, g p ∂weightedClock η R f) =
      ∫ p in slab r s, g p.1 * Mild.heat f (R-p.1) p.2 ∂η := by
  rw [← integral_indicator measurableSet_Ioc,weightedClock,
    integral_map measurable_fst.aemeasurable (hg.indicator measurableSet_Ioc).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (heat_test_meas R f).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_indicator (slab_meas r s)]
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_eq_mul,ENNReal.toReal_ofReal (G04.Dual.Forward.heat_nn f hfn _ _)]
  by_cases hp : p.1 ∈ Ioc (r:ℝ) s
  · have hp' : p ∈ slab r s := ⟨hp,trivial⟩
    simp only [Function.comp_apply,indicator_of_mem hp,indicator_of_mem hp']
    ring
  · have hp' : p ∉ slab r s := fun h => hp h.1
    simp [hp,hp']

theorem fuel_marginal_noAtoms (α : ℝ) (u : Profile) (E : ℝ≥0) :
    NullSingletonClass (((fuel α u).restrict (slab 0 E)).map Prod.fst) := by
  constructor
  intro s
  rw [Measure.map_apply measurable_fst (measurableSet_singleton s)]
  unfold fuel
  rw [restrict_withDensity (slab_meas 0 E)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton s))]
  apply measure_mono_null (inter_subset_left : _ ⊆ Prod.fst ⁻¹' {s})
  rw [show Prod.fst ⁻¹' ({s}:Set ℝ) = {s} ×ˢ (univ : Set ℝ) by ext p; simp,
    Measure.prod_prod,measure_singleton,zero_mul]

def weightedJumpLoss (X : ℝ≥0 → Iterate.Space) (R : ℝ) (f : ℝ →ᵇ ℝ) (i : Hit) : ℝ :=
  Real.exp (-weightedPre X R f i.s) * loss (weightedHit R f i).z

variable {α c R : ℝ} {W : Iterate.Family} {u : Profile} {X : ℝ≥0 → Iterate.Space}
    {r E q : ℝ≥0} {μ : Iterate.Space} {l : List Hit}

/-- Exact pathwise exponential formula for each prefix of the actual
interlaced dual, transported by a strictly positive backward heat lag.
The test horizon is only required to exceed q, not the full stopping horizon E. -/
theorem Interlaced.weighted_prefix_exponential (h : Interlaced W u X E r μ l)
    (hw : GlobalLaw α c W) (hR : (q:ℝ) < R)
    (hfuel : fuel α u (slab 0 E) < ∞) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hc : IsCadlag X) (hq : r ≤ q) (hqE : q ≤ E) :
    Real.exp (-weightedPair R f (X q) q) = Real.exp (-weightedPair R f μ r) +
      c * (∫ p in slab r q, Real.exp (-weightedPre X R f p.1) * Mild.heat f (R-p.1) p.2
        ∂(fuel α u).restrict (slab 0 E)) -
      ((l.filter fun i => decide (i.s ≤ (q:ℝ))).map (weightedJumpLoss X R f)).sum := by
  let η := (fuel α u).restrict (slab 0 E)
  let ρ := weightedClock η R f
  let : IsFiniteMeasure η := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let : IsFiniteMeasure ρ := weightedClock_finite η R f
  let : NullSingletonClass (η.map Prod.fst) := fuel_marginal_noAtoms α u E
  let : NullSingletonClass ρ := weightedClock_noAtoms η R f
  have hi : Integrable (fun s => Real.exp (-weightedPre X R f s)) ρ :=
    Integrable.of_bound (weightedPre_meas X hc R f).neg.exp.aestronglyMeasurable 1
      (ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact weightedPre_bounded X R f hfn s)
  have ht := (h.weighted_prefix hw hR hfuel f hfn hq hqE).exponential hi
  have he : (∫ s in Ioc (r:ℝ) q, Real.exp (-weightedPre X R f s) ∂weightedClock η R f) =
      ∫ p in slab r q, Real.exp (-weightedPre X R f p.1) * Mild.heat f (R-p.1) p.2 ∂η :=
    weightedClock_integral η R f hfn (fun s => Real.exp (-weightedPre X R f s))
      (weightedPre_meas X hc R f).neg.exp r q
  change _ = _ + c * (∫ s in Ioc (r:ℝ) q, Real.exp (-weightedPre X R f s) ∂weightedClock η R f) - _ at ht
  rw [he] at ht
  exact ht.trans (congrArg (fun x =>
    Real.exp (-weightedPair R f μ r) +
      c * (∫ p in slab r q, Real.exp (-weightedPre X R f p.1) * Mild.heat f (R-p.1) p.2 ∂η) - x)
    (by simp only [pay,weight,List.map_map]; rfl))

end G04.Dual.ArcTest
#print axioms G04.Dual.ArcTest.weightedClock_integral
#print axioms G04.Dual.ArcTest.fuel_marginal_noAtoms
#print axioms G04.Dual.ArcTest.Interlaced.weighted_prefix_exponential

import Unified.DotTakeover.G04Laplace.G04InterlacedR3
import Unified.DotTakeover.G04Laplace.G04FwdGaussBackwardR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.ArcTest

def weightedClock (η : Measure (ℝ × ℝ)) (R : ℝ) (f : ℝ →ᵇ ℝ) : Measure ℝ :=
  (η.withDensity (fun p => ENNReal.ofReal (Mild.heat f (R-p.1) p.2))).map Prod.fst

theorem heat_test_meas (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (fun p : ℝ × ℝ => Mild.heat f (R-p.1) p.2) :=
  (Mild.heat_cont f).measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

theorem weightedClock_finite (η : Measure (ℝ × ℝ)) [IsFiniteMeasure η] (R : ℝ) (f : ℝ →ᵇ ℝ) :
    IsFiniteMeasure (weightedClock η R f) := by
  constructor
  rw [weightedClock,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun _ => ENNReal.ofReal ‖f‖) fun p => ?_) ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Mild.heat_bound f _ _))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem weightedClock_noAtoms (η : Measure (ℝ × ℝ)) [NullSingletonClass (η.map Prod.fst)]
    (R : ℝ) (f : ℝ →ᵇ ℝ) : NullSingletonClass (weightedClock η R f) := by
  constructor
  intro r
  have h : weightedClock η R f ≪ η.map Prod.fst :=
    (withDensity_absolutelyContinuous η _).map_of_aemeasurable measurable_fst.aemeasurable
  exact h (measure_singleton r)

theorem weightedClock_real (η : Measure (ℝ × ℝ)) [IsFiniteMeasure η] (R : ℝ)
    (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x) (r s : ℝ≥0) :
    (weightedClock η R f).real (Ioc (r:ℝ) s) =
      ∫ p in slab r s, Mild.heat f (R-p.1) p.2 ∂η := by
  have hm := heat_test_meas R f
  have hi : Integrable (fun p : ℝ × ℝ => Mild.heat f (R-p.1) p.2) η :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖ (ae_of_all _ fun p => Mild.heat_bound f _ _)
  rw [weightedClock,Measure.real_def,Measure.map_apply measurable_fst measurableSet_Ioc,
    withDensity_apply _ (measurable_fst measurableSet_Ioc),
    ← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn)
      (ae_of_all _ fun p => G04.Dual.Forward.heat_nn f hfn _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun p => G04.Dual.Forward.heat_nn f hfn _ _)]
  congr 2
  ext p
  simp [slab]

theorem weightedClock_fuel_real {α R : ℝ} {u : Profile} {r s E : ℝ≥0}
    (hfuel : fuel α u (slab 0 E) < ∞)
    (hs : s ≤ E) (f : ℝ →ᵇ ℝ) (hfn : ∀ x, 0 ≤ f x) :
    (weightedClock ((fuel α u).restrict (slab 0 E)) R f).real (Ioc (r:ℝ) s) =
      ∫ p in slab r s, Mild.heat f (R-p.1) p.2 ∂fuel α u := by
  let : IsFiniteMeasure ((fuel α u).restrict (slab 0 E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [weightedClock_real _ _ _ hfn,Measure.restrict_restrict (slab_meas _ _),
    inter_eq_left.mpr (show slab r s ⊆ slab 0 E from fun p h =>
      ⟨⟨lt_of_le_of_lt r.coe_nonneg h.1.1,h.1.2.trans (NNReal.coe_le_coe.mpr hs)⟩,trivial⟩)]

def weightedHit (R : ℝ) (f : ℝ →ᵇ ℝ) (i : Hit) : Hit :=
  ⟨i.s,i.y,i.z * Mild.heat f (R-i.s) i.y⟩

end G04.Dual.ArcTest
#print axioms G04.Dual.ArcTest.weightedClock_finite
#print axioms G04.Dual.ArcTest.weightedClock_noAtoms
#print axioms G04.Dual.ArcTest.weightedClock_real
#print axioms G04.Dual.ArcTest.weightedClock_fuel_real

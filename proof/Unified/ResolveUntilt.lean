import Unified.ResolveUntiltProduct

/-! Removing the exponential charge from a backward heat test.
The Fubini bound is the price itself because the earlier exponential
multiplier cancels only part of the terminal discount. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Unified.Resolve

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a j r : ℝ} {ξ : Ω → State} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {s t : ℝ≥0} {f : Probe}

namespace Untilt

theorem remove_charge (he : TiltEquation P F X u a j) (h : Shift.RandomPaths P F a ξ X u)
    (hb : PriceInt P u a j f r t) (ht : (t:ℝ) < r) :
    let b := fun v : ℝ => ∫ ω, (f.flow (r-v)).test (X v.toNNReal ω) *
      price u a j f r v.toNNReal ω ∂P
    IntegrableOn b (Ioc (0:ℝ) (t:ℝ)) ∧
    (∫ ω, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω, tilt X u a j f r t ω ∂P) + ∫ v in Ioc (0:ℝ) (t:ℝ), b v := by
  intro b
  have ha := aux_int h hb
  have hk : (fun v => ∫ ω, aux X u a j f r t v ω ∂P) =ᵐ[volume.restrict (Ioc (0:ℝ) (t:ℝ))] b := by
    filter_upwards [ha.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with v hi hv
    have hvt : v.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hv.2
    unfold b
    simpa only [aux,Real.coe_toNNReal _ hv.1.le] using
      aux_cond (f:=f) he h hvt ht hi
  refine ⟨ha.integral_prod_left.congr hk,?_⟩
  have hw : (fun ω => (f.flow (r-t)).test (X t ω)) =ᵐ[P]
      (fun ω => tilt X u a j f r t ω +
        ∫ v in Ioc (0:ℝ) (t:ℝ), aux X u a j f r t v ω) := by
    filter_upwards [hb.prod_left_ae] with ω hω
    exact aux_primitive X hω
  rw [integral_congr_ae hw,← integral_congr_ae hk,integral_integral_swap ha]
  exact integral_add (tilt_int h j f r t) ha.integral_prod_right

end Untilt

theorem TiltEquation.untilt (he : TiltEquation P F X u a j) (h : Shift.RandomPaths P F a ξ X u)
    (hbound : Integrable (Function.uncurry (fun v : ℝ => price u a j f r v.toNNReal))
      ((volume.restrict (Ioc (0:ℝ) (t:ℝ))).prod P))
    (hst : s ≤ t) (ht : (t:ℝ) < r) :
    (∫ ω, (f.flow (r-t)).test (X t ω) ∂P) =
    (∫ ω, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω, (f.flow (r-v)).test (X v.toNNReal ω) *
        price u a j f r v.toNNReal ω ∂P := by
  have hst' := NNReal.coe_le_coe.mpr hst
  have hsub : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right hst'
  have hb : Untilt.PriceInt P u a j f r s :=
    hbound.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  obtain ⟨hi,h1⟩ := Untilt.remove_charge he h hbound ht
  have h2 := (Untilt.remove_charge he h hb (hst'.trans_lt ht)).2
  have h3 := he f r s t hst ht univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h3
  have hdiff : Ioc (s:ℝ) (t:ℝ) = Ioc (0:ℝ) (t:ℝ) \ Ioc (0:ℝ) (s:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    have hs := s.coe_nonneg
    grind
  rw [h1,h2,h3,hdiff,setIntegral_sdiff measurableSet_Ioc hi hsub]
  ring

end Unified.Resolve
#print axioms Unified.Resolve.TiltEquation.untilt

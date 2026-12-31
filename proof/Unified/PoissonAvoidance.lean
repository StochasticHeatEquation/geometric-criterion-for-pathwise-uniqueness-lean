import Unified.PoissonVoid
import Unified.PoissonCount
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

theorem MarkedPRM.finite_on_void (D : MarkedPRM a P F) {E : Set (Ω × Point)}
    (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ)))) :
    ∀ᵐ ω ∂P, D.N ω (Prod.mk ω ⁻¹' E) = 0 → intensity a (Prod.mk ω ⁻¹' E) < ∞ := by
  rw [ae_iff]
  apply void_fatou
  intro K _ ht
  let W n := exhaustion a n
  choose U hs hp hu using fun n => truncate_budget (predictable_window h (W n)) (W n) inter_subset_right K
  have sub (n) : U n ⊆ univ ×ˢ (W n).carrier := (hs n).trans inter_subset_right
  have hf (n) := MarkedPRM.count_indicator_memLp (P:=P) (W n) (sub n) (hp n)
  let V (n : ℕ) := fun ω => ENNReal.ofReal ((D.predictableIntegral (hp n) (hf n) ω)^2)
  refine ⟨V, fun n => (((Lp.stronglyMeasurable (D.predictableIntegral (hp n) (hf n))).measurable.pow_const 2).ennreal_ofReal).aemeasurable,
    fun n => capped_second D (hp n) (hf n) (fun ω => (hu n ω).trans_le (min_le_left ..)), ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => D.predictable_count (W n) (sub n) (hp n) (hf n)] with ω hw
  intro hbad
  obtain ⟨hN, hinf⟩ := not_imp.mp hbad
  filter_upwards [eventually_large (not_lt_top_iff.mp hinf) ht] with n hn
  have hnull : D.N ω (Prod.mk ω ⁻¹' U n) = 0 := measure_mono_null (preimage_mono ((hs n).trans inter_subset_left)) hN
  have cap : intensity a (Prod.mk ω ⁻¹' U n) = K := by
    rw [hu, min_eq_left]
    refine hn.trans (measure_mono ?_)
    exact fun p h => ⟨h.1,mem_univ _,h.2⟩
  unfold V
  rw [hw n, measureReal_def, measureReal_def, hnull,cap, ENNReal.toReal_zero,zero_sub,neg_sq,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht]
end Unified.Stable

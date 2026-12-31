import Unified.Local16.Exhaust
import Unified.Local16.Census
import Unified.Local16.Factor

/-! Pass from a finite window to all predictable sets. The expected
number of points under the new measure need not be finite. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)
  [F.IsComplete P] {b k : Ω × Point → ℝ}

theorem Test.selected_meas (w : Test a F) (T : ℝ≥0) (hac : Q ≪ P) :
    AEMeasurable (fun ω => ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω) Q := by
  have hm := ((w.count_predictable D T).mono (F.le T) le_rfl).ennreal_ofReal
  refine hm.aemeasurable.congr ?_
  filter_upwards [(w.census_integer D T).filter_mono hac.ae_le] with ω hw
  let _ := hw.1
  have h := w.weighted ω (D.N ω) T (fun _ => 1)
  simp only [setLIntegral_const,one_mul] at h
  have he := w.census_Iic D T T ω
  rw [min_self] at he
  rw [w.count_eq_measure,← h,← he,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem test_exhaust (a : Index) (Q : Measure Ω) (N : Ω → Measure Point)
    (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1)
    (b : Ω × Point → ℝ)
    (hm : ∀ w : Test a F, AEMeasurable
      (fun ω => ∫⁻ p, ENNReal.ofReal (b (ω,p) * w.k (ω,p)) ∂N ω) Q) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (b (ω,p) * k (ω,p)) ∂N ω ∂Q) =
      ⨆ n, ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (b (ω,p) * (Test.slice a hk h01 n).k (ω,p)) ∂N ω ∂Q := by
  let f (ω : Ω) (p : Point) := ENNReal.ofReal (b (ω,p) * k (ω,p))
  let g := fun (n : ℕ) (ω : Ω) => ∫⁻ p in spanningSets (intensity a) n, f ω p ∂N ω
  have he (n : ℕ) (ω : Ω) : g n ω =
      ∫⁻ p, ENNReal.ofReal (b (ω,p) * (Test.slice a hk h01 n).k (ω,p)) ∂N ω :=
    Test.slice_lintegral a hk h01 n ω (N ω) (fun p => b (ω,p))
  have hg (n) : AEMeasurable (g n) Q :=
    (hm (Test.slice a hk h01 n)).congr (ae_of_all _ fun ω => (he n ω).symm)
  have hu (ω) : Monotone fun n => g n ω :=
    fun _ _ h => lintegral_mono_set (monotone_spanningSets _ h)
  have hf (ω) : (∫⁻ p, ENNReal.ofReal (b (ω,p) * k (ω,p)) ∂N ω) = ⨆ n, g n ω := by
    simpa only [iUnion_spanningSets, Measure.restrict_univ, g, f] using
      (setLIntegral_iUnion_of_directed (μ := N ω) (f ω)
        (monotone_spanningSets (intensity a)).directed_le)
  simp_rw [hf]
  rw [lintegral_iSup' hg (ae_of_all _ hu)]
  exact iSup_congr fun n => lintegral_congr (he n)

theorem full_compensation (hac : Q ≪ P) (hb : MarkedPredictable F b) (T : ℝ≥0)
    (h : ∀ w : Test a F,
      (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (b (ω,p) * w.k (ω,p)) ∂intensity a ∂Q)
    (hk : MarkedPredictable F k) (h01 : ∀ z, k z = 0 ∨ k z = 1) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω ∂Q) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (b (ω,p) * k (ω,p)) ∂intensity a ∂Q := by
  have hn := test_exhaust a Q (fun ω => (D.N ω).restrict (before T)) hk h01 (fun _ => 1)
    (fun w => by simpa only [one_mul] using w.selected_meas D T hac)
  simp only [one_mul] at hn
  have hi := test_exhaust a Q (fun _ => (intensity a).restrict (before T)) hk h01 b
    (fun w => (hb.measurable.mul w.pred.measurable).ennreal_ofReal.lintegral_prod_right'.aemeasurable)
  exact hn.trans ((iSup_congr fun n => h (Test.slice a hk h01 n)).trans hi.symm)

end Unified.Local16

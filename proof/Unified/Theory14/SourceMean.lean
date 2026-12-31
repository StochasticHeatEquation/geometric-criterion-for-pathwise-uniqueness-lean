import Unified.Theory14.SourcePast
import Unified.PoissonIntegral

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {D : Finset ℤ} {δ : Measure Raw} [SigmaFinite δ] {B : Set Raw}

theorem poisson_mean (r : ℝ≥0) : ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  have h := poisson_moments r
  have he := ofReal_integral_eq_lintegral_ofReal (h.1.integrable one_le_two)
    (ae_of_all _ fun n => Nat.cast_nonneg n)
  rw [h.2.1,ENNReal.ofReal_coe_nnreal] at he
  simpa only [ENNReal.ofReal_natCast] using he.symm

theorem eval_meas (i : ↥D) (mb : MeasurableSet B) :
    Measurable (fun ω => noise D i.val ω B) :=
  (Measure.measurable_coe mb).comp (site_meas i)

theorem mean (i : ↥D) (mb : MeasurableSet B) (fb : δ B ≠ ∞) :
    ∫⁻ ω, noise D i.val ω B ∂law D δ = δ B := by
  have h := lintegral_map (μ := law D δ) (measurable_id (α := ℝ≥0∞)) (eval_meas i mb)
  rw [site_law i B mb fb,lintegral_map measurable_id hit_embedding.measurable] at h
  simpa only [id,poisson_mean,ENNReal.coe_toNNReal fb] using h.symm

theorem null_mass (i : ↥D) (mb : MeasurableSet B) (hz : δ B = 0) :
    ∀ᵐ ω ∂law D δ, noise D i.val ω B = 0 :=
  (lintegral_eq_zero_iff (eval_meas i mb)).mp
    ((mean i mb (hz ▸ ENNReal.zero_ne_top)).trans hz)

theorem mean_future (i : ↥D) {s : ℝ≥0} {E : Set (Space D)} (he : MeasurableSet[history D s] E)
    (mb : MeasurableSet B) (fb : δ B ≠ ∞) (hb : ∀ p ∈ B, s < p.1) :
    (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * noise D i.val ω B ∂law D δ) =
      law D δ E * δ B := by
  have hg : Measurable[MeasurableSpace.comap (fun ω => noise D i.val ω B) inferInstance]
      (fun ω => noise D i.val ω B) := Measurable.of_comap_le le_rfl
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    ((history D).le s) (eval_meas i mb).comap_le (future_eval δ i mb hb)
    (measurable_const.indicator he) hg,mean i mb fb,lintegral_indicator ((history D).le s _ he),
    setLIntegral_const,one_mul]

def zeroTime : Set Raw := {p | p.1 = 0}

theorem zero_meas : MeasurableSet zeroTime := measurableSet_eq_fun measurable_fst measurable_const

theorem remove_zero {μ : Measure Raw} (hz : μ zeroTime = 0) {s : ℝ≥0}
    (hb : ∀ p ∈ B, s < p.1 ∨ p.1 = 0) : μ B = μ (B ∩ (past s)ᶜ) := by
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  exact ⟨fun h => ⟨h,((hb p h).resolve_right hp).not_ge⟩,And.left⟩

theorem mean_block (hz : δ zeroTime = 0) (i : ↥D) {s : ℝ≥0} {E : Set (Space D)}
    (he : MeasurableSet[history D s] E) (mb : MeasurableSet B) (fb : δ B ≠ ∞)
    (hb : ∀ p ∈ B, s < p.1 ∨ p.1 = 0) :
    (∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω * noise D i.val ω B ∂law D δ) =
      law D δ E * δ B := by
  rw [remove_zero hz hb,← mean_future i he (mb.inter (past_meas s).compl)
    (ne_top_of_le_ne_top fb (measure_mono inter_subset_left)) (fun p h => lt_of_not_ge h.2)]
  apply lintegral_congr_ae
  filter_upwards [null_mass i zero_meas hz] with ω h
  rw [remove_zero h hb]

theorem full_zero (L : Model D) (T : ℝ≥0) : fullIntensity L T zeroTime = 0 := by
  have he : zeroTime = {0} ×ˢ (univ : Set (ℝ × ℝ)) := by ext; simp [zeroTime]
  rw [he,fullIntensity,Measure.prod_prod,dt_zero,zero_mul]

end Unified.Theory14.Source

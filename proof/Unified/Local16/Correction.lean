import Unified.Local16.Drift

/-! Uniform convergence of the compensator correction on a deterministic
horizon. The clipping in the project's definition of IsIntegral eventually
does nothing wherever the relative intensity change is nonzero. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} {f : ℝ → ℝ} {B : ℝ}

def tail (l B : ℝ) (T : ℝ≥0) (n : ℕ) :=
  ∫ p in before T \ (exhaustion a n).carrier, ‖c.envelope l B p‖ ∂intensity a

theorem tail_zero (hl : 0 < l) (B : ℝ) (T : ℝ≥0) :
    Tendsto (c.tail l B T) atTop (𝓝 0) := by
  have hi := (c.envelope_integrable hl B T).norm
  let f := fun n => (exhaustion a n).carrierᶜ.indicator (fun p => ‖c.envelope l B p‖)
  have he (n) : c.tail l B T n = ∫ p in before T, f n p ∂intensity a := by
    rw [tail, show before T \ (exhaustion a n).carrier =
      before T ∩ (exhaustion a n).carrierᶜ from rfl,
      ← setIntegral_indicator (exhaustion a n).measurable.compl]
  rw [funext he, ← integral_zero Point ℝ (μ := (intensity a).restrict (before T))]
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · exact fun n => (Integrable.indicator hi (exhaustion a n).measurable.compl).aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun p => ?_
    by_cases hp : p ∈ (exhaustion a n).carrier <;> simp [f,hp]
  · refine ae_of_all _ fun p => tendsto_const_nhds.congr' ?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by simp)
    filter_upwards [eventually_ge_atTop n] with k hk
    have hp : p ∈ (exhaustion a k).carrier := monotone_spanningSets _ hk hn
    simp [f,hp]

omit m in
theorem clipping (hf : ∀ y, |f y| ≤ B) (u : Paths.Field Ω)
    (n : ℕ) (hn : B * c.N ^ c.γ * l ≤ (n:ℝ)) (ω : Ω) (p : Point) :
    clipMark n (markField c.γ u f ω p) * c.field l u (ω,p) = c.correction l u f ω p := by
  by_cases hz : p.2.2 ∈ Ioc 0 l
  · by_cases h : (u p.1 ω p.2.1 : ℝ) ≤ c.N
    · have hg := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans c.admissible.1
      have hu := NNReal.coe_nonneg (u p.1 ω p.2.1)
      have hB := (abs_nonneg _).trans (hf 0)
      have hN := c.height
      have he : |markField c.γ u f ω p| ≤ (n:ℝ) := by
        rw [markField, max_eq_left hz.1.le, abs_mul, abs_of_pos hz.1, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hu _)]
        exact (mul_le_mul (mul_le_mul (hf _) (Real.rpow_le_rpow hu h hg)
          (Real.rpow_nonneg hu _) hB) hz.2 hz.1.le (by positivity)).trans hn
      rw [clipMark,min_eq_right (abs_le.mp he).2,max_eq_right (abs_le.mp he).1,correction]
    · simp [correction,field,tilt,amplitude,h]
  · simp [correction,field,tilt,hz]

def newPrimitive (l : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ)
    (N : Measure Point) (ω : Ω) (n : ℕ) (t : ℝ≥0) :=
  (∫ p in (exhaustion a n).carrier ∩ before t, clipMark n (markField c.γ u f ω p) ∂N) -
    ∫ p in (exhaustion a n).carrier ∩ before t,
      clipMark n (markField c.γ u f ω p) * (1 + c.field l u (ω,p)) ∂intensity a

theorem correction_error (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hm : Measurable f) (hf : ∀ y, |f y| ≤ B) (n : ℕ) (hn : B * c.N ^ c.γ * l ≤ (n:ℝ))
    (N : Measure Point) (ω : Ω) {t T : ℝ≥0} (ht : t ≤ T) :
    |c.newPrimitive l u f N ω n t - (primitive a N (markField c.γ u f ω) n t -
      ∫ p in before t, c.correction l u f ω p ∂intensity a)| ≤ c.tail l B T n := by
  let A := (exhaustion a n).carrier
  have hj := c.correction_integrable hl hu hm hf ω t
  have hk := (clipMark_integrable (exhaustion a n).finite
    (markField_measurable hu c.γ hm ω) n).mono_set (inter_subset_left (t := before t))
  have he := integral_inter_add_sdiff (exhaustion a n).measurable hj
  rw [inter_comm] at he
  have hi : IntegrableOn (fun p => ‖c.envelope l B p‖) (before T \ A) (intensity a) :=
    ((c.envelope_integrable hl B T).mono_set sdiff_subset).norm
  have hs : before t \ A ⊆ before T \ A := fun p h => ⟨(show p.1 ≤ t from h.1).trans ht,h.2⟩
  have hd : |∫ p in before t \ A, c.correction l u f ω p ∂intensity a| ≤ c.tail l B T n := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono ((hj.mono_set sdiff_subset).norm) (hi.mono_set hs)
        (fun p => (c.dominated hl hf u ω p).trans (le_abs_self _))).trans ?_)
    exact setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ h => hs h)
  unfold newPrimitive primitive
  simp only [mul_add, mul_one, c.clipping hf u n hn]
  rw [integral_add hk (hj.mono_set inter_subset_right), ← he]
  have hr (x y z w : ℝ) : x - (y + z) - (x - y - (z + w)) = w := by ring
  unfold before
  rw [hr]
  exact hd

end Unified.Local16.Control

import Unified.DotTakeover.WeightedComparison.DF5Weighted
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
The normalized positive error is uniformly integrable on the product of
the time window, the full spatial line and the original probability space.
Only indices outside the manuscript's domain are extended by zero.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

def windowMeasure (P : Measure Ω) (a b : ℝ) : Measure (ℝ × ℝ × Ω) :=
  (volume.restrict (Icc a b)).prod ((volume : Measure ℝ).prod P)

def positiveField (E : ℕ → ℝ → ℝ → Ω → ℝ) (n : ℕ) (p : ℝ × ℝ × Ω) : ℝ :=
  weight p.2.1 * max (E n p.1 p.2.1 p.2.2) 0

def normalizedField (E : ℕ → ℝ → ℝ → Ω → ℝ) (ρ a : ℝ) (n : ℕ) (p : ℝ × ℝ × Ω) : ℝ :=
  if 400*scale n < a then positiveField E n p / scale n^ρ else 0

omit m in
theorem positiveField_nonneg (E : ℕ → ℝ → ℝ → Ω → ℝ) (n : ℕ) (p : ℝ × ℝ × Ω) :
    0 ≤ positiveField E n p :=
  mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

theorem positiveField_integral
    (ei : errorInput P F X Y u v k E)
    (inner : ∀ᵐ s ∂volume.restrict (Icc a b),
      Integrable (fun x => weight x * ∫ ω, max (E n s x ω) 0 ∂P) ∧
      ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P)
    (outer : IntegrableOn (spatialError P E n) (Icc a b)) :
    Integrable (positiveField E n) (windowMeasure P a b) ∧
    (∫ p, positiveField E n p ∂windowMeasure P a b) =
      ∫ s in Icc a b, spatialError P E n s := by
  let M := (volume : Measure ℝ).prod P
  let f := positiveField E n
  have pos (p) : 0 ≤ f p := positiveField_nonneg E n p
  have m0 : Measurable f :=
    (weightTest.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (((ei n).1.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))).max measurable_const)
  have sections : ∀ᵐ s ∂volume.restrict (Icc a b),
      Integrable (fun q => f (s,q)) M := by
    filter_upwards [inner] with s hs
    have ms : Measurable (fun q => f (s,q)) := m0.comp (measurable_const.prodMk measurable_id)
    refine (integrable_prod_iff ms.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact hs.2.mono fun x hx => hx.const_mul (weight x)
    simp only [fun p => Real.norm_of_nonneg (pos p)]
    simpa only [f,positiveField,integral_const_mul] using hs.1
  have eq : ∀ᵐ s ∂volume.restrict (Icc a b),
      (∫ q, f (s,q) ∂M) = spatialError P E n s := by
    filter_upwards [sections] with s hs
    rw [integral_prod _ hs]
    simp only [f,positiveField,spatialError,integral_const_mul]
  have i : Integrable f ((volume.restrict (Icc a b)).prod M) := by
    refine (integrable_prod_iff m0.aestronglyMeasurable).mpr ⟨sections,?_⟩
    simp only [fun p => Real.norm_of_nonneg (pos p)]
    exact Integrable.congr outer (eq.mono fun _ e => e.symm)
  exact ⟨i,(integral_prod _ i).trans (integral_congr_ae eq)⟩

/-- The L¹ norm tends to zero on the unbounded product domain. A bound
for its supremum and the small-set criterion give uniform integrability. -/
theorem positive_error_uniform_integrable
    (ei : errorInput P F X Y u v k E) (ha : 0 < a)
    (inner : ∀ n, 400*scale n < a → ∀ᵐ s ∂volume.restrict (Icc a b),
      Integrable (fun x => weight x * ∫ ω, max (E n s x ω) 0 ∂P) ∧
      ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P)
    (outer : ∀ n, 400*scale n < a → IntegrableOn (spatialError P E n) (Icc a b))
    (lim : Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n^ρ)
      atTop (𝓝 0)) :
    UniformIntegrable (normalizedField E ρ a) 1 (windowMeasure P a b) ∧
    Tendsto (fun n => eLpNorm (normalizedField E ρ a n) 1 (windowMeasure P a b))
      atTop (𝓝 0) := by
  let f := normalizedField E ρ a
  let Q := windowMeasure P a b
  have ip (n) (hn : 400*scale n < a) := positiveField_integral ei (inner n hn) (outer n hn)
  have pos (n p) : 0 ≤ f n p := by
    dsimp [f,normalizedField]
    split
    · exact div_nonneg (positiveField_nonneg _ _ _) (Real.rpow_nonneg (scalePos n).le _)
    · exact le_rfl
  have i (n) : Integrable (f n) Q := by
    change Integrable (fun p => normalizedField E ρ a n p) (windowMeasure P a b)
    by_cases hn : 400*scale n < a
    · simpa only [normalizedField,ite_eq_left hn] using (ip n hn).1.div_const (scale n^ρ)
    · simp [normalizedField,hn]
  have l : Tendsto (fun n => ∫ p, f n p ∂Q) atTop (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards [scalesSmall ha] with n hn
    have c : 400*scale n < a := by linarith [scalePos n]
    simp only [f,normalizedField,ite_eq_left c,integral_div,Q,(ip n c).2]
  have eq (n) : eLpNorm (f n) 1 Q = ENNReal.ofReal (∫ p, f n p ∂Q) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (i n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (i n) (ae_of_all Q (pos n))]
    exact lintegral_congr fun p => Real.eNorm_eq_ofReal (pos n p)
  have l' : Tendsto (fun n => eLpNorm (f n) 1 Q) atTop (𝓝 0) := by
    simp only [eq]
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal l
  refine ⟨⟨unifIntegrable_of_tendsto_Lp_zero le_rfl (by simp)
    (fun n => memLp_one_iff_integrable.mpr (i n)) l',?_⟩,l'⟩
  obtain ⟨A,hA⟩ := l.bddAbove_range
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := A))
  rw [eq]
  exact ENNReal.ofReal_le_ofReal (hA (mem_range_self n))

end Unified.Theory08

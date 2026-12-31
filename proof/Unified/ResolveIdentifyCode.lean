import Unified.ResolveIdentifyCube
import Unified.Gaussian
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A countable collection of Laplace coordinates generates the measurable
space of finite measures. Taking logarithms and shrinking the thickenings
recovers compact intervals. Increasing unions then give rational half-lines. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Unified.Gaussian

abbrev ProbeIndex := ℚ × ℕ × ℕ
private def segment (r : ℚ) (k : ℕ) := Icc (-(k:ℝ)) (r:ℝ)
private lemma radius (n : ℕ) : (0:ℝ) < 1 / (n+1) := by positivity

def probe (i : ProbeIndex) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup
    (fun x => (thickenedIndicator (radius i.2.2) (segment i.1 i.2.1) x : ℝ))
    (NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous)
    1 (fun x => by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ _ _))

lemma probe_nonneg (i : ProbeIndex) (x : ℝ) : 0 ≤ probe i x := NNReal.coe_nonneg _

lemma probe_compact (i : ProbeIndex) : HasCompactSupport (probe i) := by
  have hs : IsCompact (segment i.1 i.2.1) := isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.cthickening (r:=1/((i.2.2:ℝ)+1)))
  intro x hx
  by_contra hn
  have he := thickenedIndicator_zero (radius i.2.2) (segment i.1 i.2.1)
    (fun h => hn (Metric.thickening_subset_cthickening _ _ h))
  exact hx (by change (thickenedIndicator _ _ x : ℝ) = 0; rw [he]; rfl)

lemma probe_integrable (i : ProbeIndex) : Integrable (probe i) :=
  (probe i).continuous.integrable_of_hasCompactSupport (probe_compact i)

lemma measurable_laplace (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Measurable (fun μ : FiniteMeasure ℝ => Real.exp (-pair μ f)) := by
  have he (μ : FiniteMeasure ℝ) : pair μ f =
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) f.continuous.aestronglyMeasurable
  simp_rw [he]
  exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    measurable_subtypeVal).ennreal_toReal.neg.exp

def code (μ : FiniteMeasure ℝ) : Cube ProbeIndex := fun i =>
  ⟨Real.exp (-pair μ (probe i)),(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (integral_nonneg (probe_nonneg i)))⟩

lemma measurable_code : Measurable code :=
  measurable_pi_iff.mpr fun i => (measurable_laplace _ (probe_nonneg i)).subtype_mk

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → FiniteMeasure ℝ}

private lemma segment_read (h : Measurable (code ∘ Y)) (r : ℚ) (k : ℕ) :
    Measurable (fun ω => (Y ω : Measure ℝ) (segment r k)) := by
  have hm (n : ℕ) : Measurable (fun ω => pair (Y ω) (probe (r,k,n))) := by
    have hh : Measurable (fun ω => (code (Y ω) (r,k,n) : ℝ)) :=
      measurable_subtypeVal.comp ((measurable_pi_apply _).comp h)
    simpa only [code,Real.log_exp,Pi.neg_def,neg_neg] using hh.log.neg
  have hu : Measurable (fun ω => (Y ω : Measure ℝ).real (segment r k)) := by
    apply measurable_of_tendsto_metrizable hm
    exact tendsto_pi_nhds.mpr fun ω => tendsto_integral_thickenedIndicator_of_isClosed
      (Y ω : Measure ℝ) (F:=segment r k) isClosed_Icc
      (δs:=fun n : ℕ => 1/((n:ℝ)+1)) radius tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hu.ennreal_ofReal

private lemma halfline_read (h : Measurable (code ∘ Y)) (r : ℚ) :
    Measurable (fun ω => (Y ω : Measure ℝ) (Iic (r:ℝ))) := by
  have hm : Monotone (segment r) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) le_rfl
  have he : (⋃ k, segment r k) = Iic (r:ℝ) := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨_,hx⟩
      exact hx.2
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (-x)
      exact ⟨n,neg_le.mp hn.le,hx⟩
  simp_rw [← he,hm.measure_iUnion]
  exact Measurable.iSup (segment_read h r)

/-- No topological identification of the finite-measure space is needed.
This uses its original measurable structure induced from measures. -/
lemma measurable_of_code (h : Measurable (code ∘ Y)) : Measurable Y := by
  have ht : Measurable (fun ω => (Y ω : Measure ℝ) univ) := by
    let S (n : ℕ) := Iic ((n:ℚ):ℝ)
    have hm : Monotone S := fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)
    have he : (⋃ n, S n) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n,by simpa [S] using hn.le⟩
    simp_rw [← he,hm.measure_iUnion]
    exact Measurable.iSup fun n => halfline_read h n
  have hy : Measurable (fun ω => (Y ω : Measure ℝ)) := by
    refine Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
      Real.isPiSystem_Iic_rat ?_ ht
    intro S hS
    obtain ⟨q,hq⟩ := mem_iUnion.mp hS
    rw [mem_singleton_iff.mp hq]
    exact halfline_read h q
  exact hy.subtype_mk

lemma code_law_injective {P Q : Measure (FiniteMeasure ℝ)}
    (h : P.map code = Q.map code) : P = Q := by
  have hm : Measurable[MeasurableSpace.comap code inferInstance,
      inferInstance] (id : FiniteMeasure ℝ → FiniteMeasure ℝ) :=
    @measurable_of_code _ (MeasurableSpace.comap code inferInstance) id (fun _ hS => ⟨_,hS,rfl⟩)
  ext S hS
  obtain ⟨A,hA,he⟩ := MeasurableSpace.measurableSet_comap.mp (hm hS)
  change code ⁻¹' A = S at he
  rw [← he,← Measure.map_apply measurable_code hA,← Measure.map_apply measurable_code hA,h]

end Unified.Resolve

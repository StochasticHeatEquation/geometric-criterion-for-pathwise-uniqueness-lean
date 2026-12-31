import Unified.BridgeCauchy

/-! Pathwise L¹ compensation. Extracting a Cauchy subsequence for |g| avoids
any integrability in the probability variable or completeness of the filtration. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {g : Ω × Point → ℝ} {P : Measure Ω}

def LocalOne (a : Index) (P : Measure Ω) (g : Ω × Point → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ p in {q : Point | q.1 ≤ T}, ‖g (ω,p)‖ₑ ∂intensity a) < ∞

theorem LocalOne.localCost (hg : LocalOne a P g) : LocalCost a P g := by
  intro T
  filter_upwards [hg T] with ω hw
  exact lt_of_le_of_lt (lintegral_mono fun _ ↦ min_le_right ..) hw

theorem LocalOne.abs (hg : LocalOne a P g) : LocalOne a P (fun z ↦ |g z|) := by
  simpa only [LocalOne,Real.eNorm_eq_ofReal_abs,abs_abs] using hg

theorem LocalOne.integrable (hg : LocalOne a P g) (h : MarkedPredictable F g) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ g (ω,p)) {q : Point | q.1 ≤ T} (intensity a) := by
  filter_upwards [hg T] with ω hw
  exact ⟨(h.measurable.comp measurable_prodMk_left).aestronglyMeasurable, hw⟩

theorem Approx.section_limit {u : ℕ → Ω × Point → ℝ} (hu : Approx a F g u)
    {ω : Ω} {N : Measure Point} (hi : Integrable (fun p ↦ g (ω,p)) N) :
    Tendsto (fun n ↦ ∫ p, u n (ω,p) ∂N) atTop (𝓝 (∫ p, g (ω,p) ∂N)) :=
  tendsto_integral_of_dominated_convergence (fun p ↦ |g (ω,p)|)
    (fun n ↦ ((hu.finite n).pred.measurable.comp measurable_prodMk_left).aestronglyMeasurable)
    hi.abs (fun n ↦ ae_of_all _ fun p ↦ hu.dom n (ω,p)) (ae_of_all _ fun p ↦ hu.lim (ω,p))

namespace MarkedPRM
variable [IsProbabilityMeasure P] (D : MarkedPRM a P F)

theorem integrable_N (h : MarkedPredictable F g) (hg : LocalOne a P g) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p ↦ g (ω,p)) {q : Point | q.1 ≤ T} (D.N ω) := by
  let f := fun z ↦ |g z|
  let u := trunc (exhaustion a) Nat.cast f
  have hf : MarkedPredictable F f := continuous_abs.measurable.comp h
  have hu : Approx a F f u := canonical hf a
  obtain ⟨φ,hφ,hc⟩ := Unified.BridgeLimit.extract
    (M := fun n ↦ D.value (u n)) (D.value_cross hg.abs.localCost hu hu)
  have hN (n : ℕ) : ∀ᵐ ω ∂P, Integrable (fun p ↦ u n (ω,p)) (D.N ω) := by
    obtain ⟨A,hA⟩ := (hu.finite n).support
    obtain ⟨B,hB⟩ := (hu.finite n).bounded
    filter_upwards [CountProof.N_fin D A] with ω hw
    exact finite_section A (hu.finite n).pred hB hA ω hw
  filter_upwards [hc,hg.abs.integrable hf T,ae_all_iff.mpr hN] with ω hw hi hn
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
    ((hw T).cauchySeq (show T ∈ Iic T from mem_Iic.mpr le_rfl))
  let M := (D.N ω).restrict {q : Point | q.1 ≤ T}
  have ht : Tendsto (fun n ↦ ∫ p, u (φ n) (ω,p) ∂M) atTop
      (𝓝 (L + ∫ p in {q : Point | q.1 ≤ T}, f (ω,p) ∂intensity a)) := by
    refine (hL.add ((hu.section_limit hi).comp hφ)).congr' (Eventually.of_forall fun n ↦ ?_)
    exact sub_add_cancel ..
  have hu0 (n : ℕ) (p : Point) : 0 ≤ u n (ω,p) := by
    unfold u trunc
    by_cases hp : p ∈ (exhaustion a n).carrier
    · rw [indicator_of_mem hp]
      exact le_max_of_le_right (le_min (Nat.cast_nonneg _) (abs_nonneg _))
    · rw [indicator_of_notMem hp]
  have ht' := (ENNReal.tendsto_ofReal ht).liminf_eq
  have he (n : ℕ) : ENNReal.ofReal (∫ p, u (φ n) (ω,p) ∂M) =
      ∫⁻ p, ENNReal.ofReal (u (φ n) (ω,p)) ∂M :=
    ofReal_integral_eq_lintegral_ofReal (hn (φ n)).integrableOn (ae_of_all _ (hu0 _))
  simp_rw [he] at ht'
  refine ⟨(h.measurable.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (le_trans ?_ (lintegral_liminf_le
    (μ := M) (u := atTop) (f := fun n p ↦ ENNReal.ofReal (u (φ n) (ω,p)))
    fun n ↦ ((hu.finite (φ n)).pred.measurable.comp measurable_prodMk_left).ennreal_ofReal)) ?_
  · apply lintegral_mono
    intro p
    change ‖g (ω,p)‖ₑ ≤ _
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.tendsto_ofReal ((hu.lim (ω,p)).comp hφ)).liminf_eq.symm.le
  · rw [ht']
    exact ENNReal.ofReal_lt_top

theorem converges_one_approx (h : MarkedPredictable F g) (hg : LocalOne a P g)
    {u : ℕ → Ω × Point → ℝ} (hu : Approx a F g u) : D.Converges u (D.value g) := by
  refine Unified.BridgeLimit.of_subsequence (M := fun n ↦ D.value (u n))
    (D.value_cross hg.localCost hu hu) (φ := id) tendsto_id ?_
  filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ D.integrable_N h hg n),
    ae_all_iff.mpr (fun n : ℕ ↦ hg.integrable h n)] with ω hn hi t
  obtain ⟨n,ht⟩ := exists_nat_ge t
  have hs : {q : Point | q.1 ≤ t} ⊆ {q : Point | q.1 ≤ (n : ℝ≥0)} :=
    fun _ hq ↦ le_trans hq ht
  exact (hu.section_limit ((hn n).mono_set hs)).sub (hu.section_limit ((hi n).mono_set hs))

theorem converges_one (h : MarkedPredictable F g) (hg : LocalOne a P g) :
    D.Converges (trunc (exhaustion a) Nat.cast g) (D.value g) :=
  D.converges_one_approx h hg (canonical h a)

end MarkedPRM
end Unified.Stable

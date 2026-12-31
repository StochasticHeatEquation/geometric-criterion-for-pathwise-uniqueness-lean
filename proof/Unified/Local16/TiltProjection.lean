import Unified.Local16.TiltWindow

/-! Identify both limits by a common subsequence in the same sample space.
Only null sets pass between the terminal law and the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E} {L : ℝ≥0 → Ω → E}

def biasIntegral (c : Control a) (l : ℝ) (u : Paths.Field Ω)
    (H : Ω × Point → E) (t : ℝ≥0) (ω : Ω) :=
  ∫ p in before t, c.field l u (ω,p) • H (ω,p) ∂intensity a

theorem JumpTilt.coordinate (j : JumpTilt c D μ X u l I Z Q) (hs : LocalSolution D c.γ μ X u)
    (h : Vector.Pred F H) (R : E →L[ℝ] ℝ)
    {g : Ω × Point → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hg : Compensated D g J)
    (hd : ∀ z, ‖g z‖ ≤ ‖R‖ * ‖H z‖)
    (he : ∀ ω, ∀ p : Point, 0 < p.1 → p.1 ≤ T → g (ω,p) = R (H (ω,p)))
    (hc : ∀ ω, IntegrableOn (fun p => c.field l u (ω,p) • H (ω,p)) (before T) (intensity a))
    (hL : Vector.Converges (Q T) T (c.primitives D l u H) L) :
    ∀ᵐ ω ∂Q T, ∀ t ≤ T, J t ω = R (L t ω + c.biasIntegral l u H t ω) := by
  have hu := hs.paths.predictable
  have hb := fun z => (j.small z).1
  have hg' := Vector.masked_approx a h hg.predictable hd (norm_nonneg R)
  have hm := (D.approx_iff hg.localCost hg.predictable hg' J).mpr hg.isIntegral
  let V := fun n => D.value (Vector.masked a H g n)
  have hv : Vector.Converges P T V J := by
    intro r hr
    simpa only [V, Real.norm_eq_abs] using hm T r hr
  obtain ⟨φ,hφ,hx⟩ := Vector.pair_limit hv hv
  have hl : Vector.Converges (Q T) T (fun n => c.primitives D l u H (φ n)) L :=
    fun r hr => (hL r hr).comp hφ.tendsto_atTop
  obtain ⟨ψ,hψ,hy⟩ := Vector.pair_limit hl hl
  have : IsProbabilityMeasure (c.law D j.cutoff hu hb T) := c.law_probability D j.cutoff hu hb T
  have hi (n : ℕ) := c.vector_one D j.cutoff hu hb (Vector.thin_pred a h n) T
    (Vector.one_of_dom (Vector.thin_pred a h n) ((Vector.thin_approx a h).finite n)
      (fun z => le_abs_self _) T)
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  have hi' := ae_all_iff.mpr hi
  rw [← (j.canonical hs).2] at hi'
  filter_upwards [(j.equivalent T _).mpr hx,hy,hi',(j.equivalent T _).mpr hz]
    with ω hω hω' hN h₀ t ht
  have hb' : Measurable (fun p => c.field l u (ω,p)) := j.predictable.measurable.comp (measurable_prodMk_left (x := ω))
  have hsub : before t ⊆ before T := fun _ hp => le_trans hp ht
  have hdct := Vector.thin_correction_limit a h.measurable ω hb' _ ((hc ω).mono_set hsub)
  have hl' := (hω' t ht).1.add (hdct.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  refine tendsto_nhds_unique (((hω t ht).1.comp hψ.tendsto_atTop).congr ?_)
    ((R.continuous.tendsto _).comp hl')
  intro k
  let n := φ (ψ k)
  have hk : IntegrableOn (fun p => c.field l u (ω,p) • Vector.thin a H n (ω,p))
      (before T) (intensity a) := by
    refine (hc ω).norm.mono' (hb'.smul ((Vector.thin_pred a h n).measurable.comp
      (measurable_prodMk_left (x := ω)))).aestronglyMeasurable ?_
    filter_upwards with p
    rcases Vector.thin_cases a H n (ω,p) with e|e <;> simp [e]
  exact Vector.window_identity D R (c.field l u) n ω ht (he ω)
    (measure_eq_zero_iff_ae_notMem.mp h₀) (hN n).1 (hN n).2 hk

end Unified.Local16.Control

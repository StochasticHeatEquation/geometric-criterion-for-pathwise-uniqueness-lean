import Unified.TailInterface
import Unified.DotTakeover.GroupClockSlab

/- The distance test from Unified.Local20.MeasurableAtom also works
   for a predictable representative that is only a.e. in L². -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv InnerProductSpace
noncomputable section
namespace Unified.Local20.SignedCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {σ : Ω → SignedMeasure ℝ} {b X H : Ω → Field} {a B N : ℝ}
    {M : ℝ≥0 → Ω → Conv.Space} {J L : ℝ≥0 → Ω → Hilbert}

open TopologicalSpace Real
private theorem measurable_of_dist {X : Type*} [MeasurableSpace X] {F : X → Hilbert}
    (hd : ∀ b : Hilbert, Measurable (fun a => dist (F a) b)) : Measurable F := by
  let S := {s : Set Hilbert | IsOpen s ∧ MeasurableSet (F ⁻¹' s)}
  have hS : IsTopologicalBasis S := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.1) ?_
    intro b u hbu hu
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hu b hbu
    exact ⟨Metric.ball b r, ⟨Metric.isOpen_ball, measurableSet_lt (hd b) measurable_const⟩,
      Metric.mem_ball_self hr, hs⟩
  refine measurable_of_isOpen fun s hs => ?_
  obtain ⟨t,ht,hc,he⟩ := hS.exists_countable_biUnion_of_isOpen hs
  rw [he]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hc fun u hu => (ht hu).2


theorem vector_meas (px : Tail.Pred F (readField X)) {V : Ω → Hilbert}
    (hv : ∀ᵐ w ∂P, V w =ᵐ[slab] X w) : AEMeasurable V P := by
  classical
  obtain ⟨A,hA,hm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hv)
  let Y := Aᶜ.indicator V
  have hgood : ∀ᵐ w ∂P, w ∉ A := ae_iff.mpr (by simpa using hzero)
  refine ⟨Y,?_,?_⟩
  · apply measurable_of_dist
    intro c
    have hd := (px.meas.sub ((Lp.stronglyMeasurable c).measurable.comp measurable_snd)).pow_const
      (2 : ℕ)
    let d := fun w => √(∫ p, (extension X w p - c p)^2 ∂slab)
    have hm' : Measurable d := Real.continuous_sqrt.measurable.comp
      (hd.stronglyMeasurable.integral_prod_right' (ν := slab)).measurable
    have he : (fun w => dist (Y w) c) = A.piecewise (fun _ => dist 0 c) d := by
      ext w
      by_cases hw : w ∈ A
      · simp [Y,Set.piecewise,hw]
      have hx : V w =ᵐ[slab] X w := by
        by_contra h
        exact hw (hA h)
      simp only [Y,Set.indicator_of_mem (show w ∈ Aᶜ from hw),piecewise_eq_of_notMem _ _ _ hw,d]
      rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (V w) c,hx,extension_ae X w] with p hp hq hu
      simp only [hp,Pi.sub_apply,hq,hu,Real.inner_apply,sq]
    rw [he]
    exact Measurable.piecewise hm measurable_const hm'
  filter_upwards [hgood] with w hw
  exact (Set.indicator_of_mem (show w ∈ Aᶜ from hw) V).symm

structure Result (P : Measure Ω) (σ : Ω → SignedMeasure ℝ)
    (J L : ℝ≥0 → Ω → Hilbert) (X : Ω → Field) : Prop where
  mild : ∀ᵐ w ∂P, (physical (initial σ w) + J 1 w : Hilbert) =ᵐ[slab] X w
  vector : Integrable (fun w => physical (initial σ w) + J 1 w) P
  member : ∀ᵐ w ∂P, MemLp (X w) 2 slab
  mean : (∫⁻ w, eLpNorm (X w) 2 slab ∂P) < ∞
  zero : ∀ᵐ w ∂P, J 0 w = 0
  maximal : (∫⁻ w, Tail.maximum 0 1 J w ∂P) < ∞
  integrable_max : Integrable (fun w => (Tail.maximum 0 1 J w).toReal) P
  weighted_again : ∀ᵐ w ∂P, ∀ t, L t w =ᵐ[slab] weight • (J t w : Field)

theorem physical_result (px : Tail.Pred F (readField X))
    (h : Unweighted P (initial σ) M X) (he : ∀ᵐ w ∂P, ∀ t, restrictHeat (M t w) = L t w)
    (hj : ∀ᵐ w ∂P, ∀ t, physical (M t w) = J t w)
    (ha : Adapted F J) (hc : ∀ w, IsCadlag (fun t => J t w))
    (hz : ∀ᵐ w ∂P, ∀ s ≤ (0:ℝ≥0), J s w = 0) : Result P σ J L X := by
  have hu : ∀ᵐ w ∂P, (physical (initial σ w) + J 1 w : Hilbert) =ᵐ[slab] X w := by
    filter_upwards [h.mild,hj] with w hw hw'
    rw [← hw' 1,← map_add]
    exact (physical_ae _).trans hw
  have hi : (∫⁻ w, Tail.maximum 0 1 J w ∂P) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.maximum
    filter_upwards [hj] with w hw
    unfold Tail.maximum
    refine iSup₂_mono fun s hs => ?_
    rw [← hw,← hw 0,← map_sub]
    exact eNorm_le_iff_norm_le.mpr (physical_norm _)
  have hm := Tail.maximum_meas ha hc 0 1
  refine ⟨hu,⟨(vector_meas px hu).aestronglyMeasurable,?_⟩,h.mem,h.mean,hz.mono
    (fun _ hw => hw 0 le_rfl),hi,
    (integrable_toReal_iff hm.aemeasurable ((ae_lt_top hm hi.ne).mono fun _ hw => hw.ne)).mpr hi.ne,?_⟩
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.mean
    filter_upwards [hu] with w hw
    rw [Lp.eNorm_def,eLpNorm_congr_ae hw]
  filter_upwards [hj,he] with w hw hw' t
  rw [← hw' t,← hw t]
  filter_upwards [restrictHeat_ae (M t w),physical_ae (M t w)] with p hp hq
  exact hp.trans (congrArg (weight p * ·) hq.symm)

end Unified.Local20.SignedCut
#print axioms Unified.Local20.SignedCut.vector_meas
#print axioms Unified.Local20.SignedCut.physical_result

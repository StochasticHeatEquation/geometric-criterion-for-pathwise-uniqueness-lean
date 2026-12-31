import Actual.Chain
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Metric
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Type*} [MeasurableSpace B] [MetricSpace B] [BorelSpace B]
    {X : ∀ n, Ωn n → B} {Z : Ω → B}

theorem closed_limsup (law : TendstoInDistribution X atTop Z Pn P)
    {s : Set B} (hs : IsClosed s) :
    limsup (fun n => Pn n (X n ⁻¹' s)) atTop ≤ P (Z ⁻¹' s) := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto law.tendsto hs
  simpa only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (law.forall_aemeasurable _) hs.measurableSet,
    Measure.map_apply_of_aemeasurable law.aemeasurable_limit hs.measurableSet] using h

/-- Portmanteau for moving bad events. No measurability of the events is needed. -/
theorem moving_limsup (law : TendstoInDistribution X atTop Z Pn P)
    (s : ℕ → Set B) (t : Set B)
    (h : ∀ x ∉ t, ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 x, z.2 ∉ s z.1) :
    limsup (fun n => Pn n (X n ⁻¹' s n)) atTop ≤ P (Z ⁻¹' t) := by
  let K := fun k : ℕ => closure {x | ∃ n ≥ k, x ∈ s n}
  have hc (k) : IsClosed (K k) := isClosed_closure
  have ha : Antitone K := fun _ _ h => closure_mono fun _ ⟨n,hn,hx⟩ => ⟨n,h.trans hn,hx⟩
  have hi : (⋂ k, K k) ⊆ t := by
    intro x hx
    by_contra ht
    obtain ⟨u,hu,v,hv,hp⟩ := eventually_prod_iff.mp (h x ht)
    obtain ⟨k,hk⟩ := eventually_atTop.1 hu
    obtain ⟨o,ho,hopen,hx'⟩ := _root_.mem_nhds_iff.mp hv
    obtain ⟨y,hy,n,hn,he⟩ := _root_.mem_closure_iff.mp (mem_iInter.mp hx k) o hopen hx'
    exact hp (hk n hn) (ho hy) he
  have hd := tendsto_measure_iInter_atTop (μ:=P.map Z) (fun k =>
    (hc k).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  apply le_trans (b:=(P.map Z) (⋂ k, K k))
  · apply ge_of_tendsto' hd
    intro k
    rw [Function.comp_apply,Measure.map_apply_of_aemeasurable law.aemeasurable_limit
      (hc k).measurableSet]
    refine le_trans (limsup_le_limsup ?_) (closed_limsup law (hc k))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact measure_mono fun ω hw => subset_closure ⟨n,hn,hw⟩
  · rw [Measure.map_apply_of_aemeasurable law.aemeasurable_limit
      (MeasurableSet.iInter fun k => (hc k).measurableSet)]
    exact measure_mono (preimage_mono hi)

theorem graph_law [BorelSpace (B × ℝ)]
    (law : TendstoInDistribution X atTop Z Pn P)
    {Y : ∀ n, Ωn n → ℝ} {Y' : Ω → ℝ}
    (hy : ∀ n, AEMeasurable (Y n) (Pn n)) (hz : AEMeasurable Y' P)
    (approx : ∀ (ε : ℝ), 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ f : B → ℝ, Continuous f ∧
      (∀ᶠ n in atTop, Pn n {ω | ε < |Y n ω - f (X n ω)|} ≤ η) ∧
      P {ω | ε < |Y' ω - f (Z ω)|} ≤ η) :
    TendstoInDistribution (fun n ω => (X n ω,Y n ω)) atTop (fun ω => (Z ω,Y' ω)) Pn P := by
  have hu (n) := (law.forall_aemeasurable n).prodMk (hy n)
  have hv := law.aemeasurable_limit.prodMk hz
  refine ⟨hu,hv,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro s hs
  simp only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (hu _) hs.measurableSet,
    Measure.map_apply_of_aemeasurable hv hs.measurableSet]
  let d := fun k : ℕ => 1/((k:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 (k) : 0 < d k := by unfold d; positivity
  let L := fun k => cthickening (d k + d k) s
  have hk (k) : IsClosed (L k) := isClosed_cthickening
  have ha : Antitone L := by
    intro i j hij
    have h : d j ≤ d i := one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact cthickening_mono (add_le_add h h) _
  have hlim := tendsto_measure_iInter_atTop (μ:=P.map (fun ω => (Z ω,Y' ω)))
    (fun k => (hk k).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  have he := ENNReal.tendsto_ofReal hd
  have hsum := (hlim.add he).add he
  rw [ENNReal.ofReal_zero,add_zero,add_zero] at hsum
  apply le_trans (ge_of_tendsto' hsum ?_)
  · have hsub : (⋂ k, L k) ⊆ s := by
      intro x hx
      rw [← hs.closure_eq,mem_closure_iff_infEDist_zero]
      have hl := ENNReal.tendsto_ofReal (hd.add hd)
      rw [zero_add,ENNReal.ofReal_zero] at hl
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hl fun k =>
        mem_cthickening_iff.mp (mem_iInter.mp hx k))
    rw [Measure.map_apply_of_aemeasurable hv (MeasurableSet.iInter fun k => (hk k).measurableSet)]
    exact measure_mono (preimage_mono hsub)
  · intro k
    obtain ⟨f,hf,h1,h2⟩ := approx (d k) (h0 k) _ (ENNReal.ofReal_pos.mpr (h0 k))
    let K := (fun x => (x,f x)) ⁻¹' cthickening (d k) s
    have hc : IsClosed K := isClosed_cthickening.preimage (continuous_id.prodMk hf)
    have hupp : P (Z ⁻¹' K) ≤ P ((fun ω => (Z ω,Y' ω)) ⁻¹' L k) + ENNReal.ofReal (d k) := by
      refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add le_rfl h2))
      intro ω hω
      by_cases h : d k < |Y' ω - f (Z ω)|
      · exact Or.inr h
      exact Or.inl (cthickening_cthickening_subset (h0 k).le (h0 k).le s
        (mem_cthickening_of_dist_le (Z ω,Y' ω) (Z ω,f (Z ω)) _ _ hω
          (by simpa [Prod.dist_eq,Real.dist_eq,(h0 k).le] using le_of_not_gt h)))
    rw [Function.comp_apply,Measure.map_apply_of_aemeasurable hv (hk k).measurableSet]
    have hcst : limsup (fun _ : ℕ => ENNReal.ofReal (d k)) atTop = ENNReal.ofReal (d k) :=
      tendsto_const_nhds.limsup_eq
    refine (limsup_le_limsup ?_).trans ((ENNReal.limsup_add_le (fun n => Pn n (X n ⁻¹' K))
      (fun _ => ENNReal.ofReal (d k))).trans (add_le_add ((closed_limsup law hc).trans hupp) hcst.le))
    filter_upwards [h1] with n hn
    refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add le_rfl hn))
    intro ω hω
    by_cases h : d k < |Y n ω - f (X n ω)|
    · exact Or.inr h
    exact Or.inl (mem_cthickening_of_dist_le (X n ω,f (X n ω)) (X n ω,Y n ω) _ _ hω
      (by simpa [Prod.dist_eq,Real.dist_eq,(h0 k).le,abs_sub_comm] using le_of_not_gt h))
end SHEClosed.Actual.Limit

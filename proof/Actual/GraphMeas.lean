import Actual.GraphComplete
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)

omit [IsProbabilityMeasure P] in
theorem span_observed {S : Set Block}
    (h : ∀ p ∈ S, Measurable[G] (fun ω => draw (R ω) p))
    {z : PlaneL × RandomL P} (hz : z ∈ cellSpan hr hl S) :
    ∃ f : Ω → ℝ, Measurable[G] f ∧ ⇑z.2 =ᵐ[P] f := by
  unfold cellSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨_,h p hp,(draw_lp hr hl p).coeFn_toLp⟩
  | zero => exact ⟨_,measurable_const (a:=(0:ℝ)),Lp.coeFn_zero _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,he⟩ := hx
    obtain ⟨g,hg,hg'⟩ := hy
    exact ⟨_,hf.add hg,(Lp.coeFn_add _ _).trans (he.add hg')⟩
  | smul a x _ hx =>
    obtain ⟨f,hf,he⟩ := hx
    refine ⟨_,hf.const_mul a,(Lp.coeFn_smul a x.2).trans ?_⟩
    filter_upwards [he] with ω hw
    exact congrArg (a * ·) hw

omit [IsProbabilityMeasure P] in
theorem closed_observed {S : Set Block}
    (h : ∀ p ∈ S, Measurable[G] (fun ω => draw (R ω) p))
    {z : PlaneL × RandomL P} (hz : z ∈ (cellSpan hr hl S).topologicalClosure) :
    Measurable[aug P G] (⇑z.2) := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (cellSpan hr hl S : Set (PlaneL × RandomL P)) from hz)
  choose f hf he using fun n => span_observed hr hl h (hx n)
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_Lp ht.snd_nhds).exists_seq_tendsto_ae
  refine aug_meas (Measurable.limsup (fun i => hf (u i))) ?_
  filter_upwards [hu,ae_all_iff.mpr he] with ω hw he'
  simp only [← he']
  exact hw.limsup_eq.symm

open scoped symmDiff
omit [IsProbabilityMeasure P] in
theorem aug_filter (F : Filtration ℝ≥0 m) [F.IsComplete P] (t : ℝ≥0) :
    aug P (F t) ≤ F t := by
  rintro s ⟨u,hu,he⟩
  have h : MeasurableSet[F t] (u ∆ s) :=
    Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr he.symm) t
  exact (hu.symmDiff h).congr (symmDiff_symmDiff_cancel_left _ _)

end SHEClosed.Actual.Tight

import Unified.Theory15.MildAfterCutDriver
import Unified.Theory15.MixedMassSuperMild

/- Continuous compactly supported tests imply equality on one event.
   Zero extension is used only to apply the existing separation lemma. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u b : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}

def Represents (r T : ℝ≥0) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (M : ℝ≥0 → Ω → E r T) (ω : Ω) : Prop :=
  Integrable (realField u ω) (slab r T) ∧
  (∃ h : MeasureTheory.MemLp (realField u ω) 2 (slab r T),
    h.toLp (realField u ω) = start r T (X r ω) + M T ω) ∧
  (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) =ᵐ[slab r T] fun p =>
    (∫ z, heatKernel (p.1-r) (p.2-z) ∂(X r ω : Measure ℝ)) + (M T ω) p

omit m in
theorem observe_field {ω : Ω} (hi : Integrable (realField u ω) (slab r T)) (G : Mild.Source) :
    (∫ p, G.g p * realField u ω p ∂slab r T) = ∫ s in Ioc (r:ℝ) T, G.observe u ω s := by
  have hg := hi.bdd_mul G.cont.aestronglyMeasurable (ae_of_all _ fun p => G.bound p.1 p.2)
  rw [slab_eq] at hg ⊢
  exact integral_prod _ hg

theorem separate {f : Ω → ℝ × ℝ → ℝ} {k : Ω → E r T}
    (hf : ∀ᵐ ω ∂P, Integrable (f ω) (slab r T))
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P,
      (∫ p, G.g p * f ω p ∂slab r T) = inner ℝ (observe r T G) (k ω)) :
    ∀ᵐ ω ∂P, f ω =ᵐ[slab r T] k ω := by
  have hs := measurable_region r T
  have hi : ∀ᵐ ω ∂P, LocallyIntegrable ((region r T).indicator (f ω)) volume :=
    hf.mono fun _ hw => ((integrable_indicator_iff hs).mpr hw).locallyIntegrable
  have hj : ∀ᵐ ω ∂P, LocallyIntegrable ((region r T).indicator (k ω)) volume :=
    .of_forall fun ω => ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
      (Lp.memLp (k ω))).locallyIntegrable (by norm_num)
  have hid := Conv.separate (f := fun ω => (region r T).indicator (f ω))
    (k := fun ω => (region r T).indicator (k ω)) hi hj (fun G => by
      filter_upwards [he G] with ω hw
      simp only [← indicator_mul_right]
      rw [integral_indicator hs,integral_indicator hs,hw,observe_pair])
  filter_upwards [hid] with ω hw
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem hs] with p hp h
  simpa only [indicator_of_mem h] using hp

open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a} {M : ℝ≥0 → Ω → E r T}

theorem represents (q : d.Equation c γ μ X u) (j : Driven d r T (amplitude c γ u) M) :
    ∀ᵐ ω ∂P, Represents r T X u M ω := by
  have hi : ∀ᵐ ω ∂P, Integrable (realField u ω) (slab r T) := by
    filter_upwards [(equation_mild q).all_windows] with ω hw
    have h := (hw T).2.2
    rw [← strip_eq] at h
    exact h.mono_measure (slab_le r T)
  have hid : ∀ᵐ ω ∂P, realField u ω =ᵐ[slab r T] (start r T (X r ω) + M T ω : E r T) := by
    refine separate (k := fun ω => start r T (X r ω) + M T ω) hi (fun G => ?_)
    filter_upwards [hi,driven_pair q j G] with ω hw he
    exact (observe_field hw G).trans he
  filter_upwards [hi,hid] with ω hi' hw
  have h := (Lp.memLp _).ae_eq hw.symm
  refine ⟨hi',⟨h,Lp.ext (h.coeFn_toLp.trans hw)⟩,?_⟩
  refine hw.trans ?_
  filter_upwards [Lp.coeFn_add (start r T (X r ω)) (M T ω),start_ae r T (X r ω)] with p hp he
  rw [hp,Pi.add_apply,he]

omit m in
theorem same_value {N : ℝ≥0 → Ω → E r T} {ω : Ω}
    (hm : Represents r T X u M ω) (hn : Represents r T X u N ω) :
    M T ω = N T ω := by
  obtain ⟨h,he⟩ := hm.2.1
  obtain ⟨_,hf⟩ := hn.2.1
  exact add_left_cancel (he.symm.trans hf)

end Unified.Theory15.AfterCut

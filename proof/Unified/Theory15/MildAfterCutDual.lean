import Unified.Theory15.MildAfterCutTest

/- Pathwise right endpoint approximation. No simultaneous-in-s terminal
   assumption is used. The only stochastic limit is the existing bounded
   convergence theorem for the scalar stochastic integral. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Mild Gaussian
open Local16.ClockRoot

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a : ℝ}
    {r T : ℝ≥0} {J : Test → Ω → ℝ}

def residual (X : Paths.Process Ω) (r : ℝ≥0) (G : Source) (s : ℝ) (ω : Ω) :=
  (Ici (r:ℝ)).indicator
    (fun t : ℝ => pair (X t.toNNReal ω) (G.slice t) - pair (X r ω) (shifted r G t)) s

omit m in
theorem residual_eq (X : Paths.Process Ω) (r : ℝ≥0) (G : Source) (ω : Ω) :
    (fun s => residual X r G s ω) =
      (Ioi (r:ℝ)).indicator
        (fun s : ℝ => pair (X s.toNNReal ω) (G.slice s) - pair (X r ω) (shifted r G s)) := by
  ext s
  rcases lt_trichotomy s (r:ℝ) with h | h | h
  · simp [residual,h.not_ge,h.not_gt]
  · subst s
    simp [residual,shifted,show heat (G.slice r) 0 = G.slice r from funext (heat_zero _)]
  · simp [residual,h,h.le]

omit m in
theorem residual_right {ω : Ω} (hc : IsCadlag (fun t => X t ω))
    (r : ℝ≥0) (G : Source) (s : ℝ) :
    ContinuousWithinAt (fun t => residual X r G t ω) (Ici s) s := by
  rcases le_or_gt (r:ℝ) s with hs|hs
  · apply ((G.path_right hc s).sub
      (pair_cont r G (X r ω)).continuousWithinAt).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact indicator_of_mem (show t ∈ Ici (r:ℝ) from hs.trans ht) _
    · exact indicator_of_mem (show s ∈ Ici (r:ℝ) from hs) _
  · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht
      exact indicator_of_notMem (show t ∉ Ici (r:ℝ) from not_le.mpr ht) _
    · exact indicator_of_notMem (show s ∉ Ici (r:ℝ) from not_le.mpr hs) _

theorem residual_ae (op : Operator P X T J) (h : Paths.WeakData P F a μ X u)
    (r : ℝ≥0) (G : Source) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) T) :
    residual X r G s =ᵐ[P] J (after r (G.kernel s)) := by
  by_cases hl : (r:ℝ) ≤ s
  · have hrs : r ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le]; exact hl
    have ht := op.restrict (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    filter_upwards [terminal ht h.cadlag h.initial hrs _ (G.slice_integrable s)] with ω hw
    rw [Real.coe_toNNReal _ hs.1.le] at hw
    unfold residual
    rw [indicator_of_mem (show s ∈ Ici (r:ℝ) from hl)]
    exact sub_eq_iff_eq_add'.mpr hw
  · have hsr := Real.toNNReal_le_iff_le_coe.mpr (le_of_not_ge hl)
    have he : after r (G.kernel s) = 0 := by
      ext z
      by_cases hz : r < z.1
      · simp [after,Source.kernel,backward,onTime,hz,not_le_of_gt (hsr.trans_lt hz)]
      · simp [after,hz]
    rw [he]
    filter_upwards [op.zero] with ω hw
    simp [residual,hl,hw]

theorem duality (op : Operator P X T J) (h : Paths.WeakData P F a μ X u)
    (r : ℝ≥0) (G : Source) :
    Good (after r (G.potential T)) ∧ ∀ᵐ ω ∂P,
      (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
      (∫ s in Ioc (r:ℝ) T, pair (X r ω) (shifted r G s)) +
        J (after r (G.potential T)) ω := by
  have ha : ∀ᵐ ω ∂P,
      (∀ s ∈ Ioc (0:ℝ) T, ContinuousWithinAt (fun t => residual X r G t ω) (Ici s) s) ∧
      ∃ B : ℝ, ∀ s ∈ Ioc (0:ℝ) T, ‖residual X r G s ω‖ ≤ B := by
    filter_upwards [h.cadlag] with ω hw
    obtain ⟨B,hB⟩ := G.path_bound hw T
    refine ⟨fun s _ => residual_right hw r G s,B + G.B * (X r ω).mass,fun s hs => ?_⟩
    apply (norm_indicator_le_norm_self _ _).trans
    exact (norm_sub_le ..).trans (add_le_add (hB s hs)
      (Clock.pairing_bound (shifted_bound r G s) (X r ω)))
  have hK (s : ℝ) (_ : s ∈ Ioc (0:ℝ) T) (z : ℝ≥0 × ℝ) :
      ‖after r (G.kernel s) z‖ ≤ G.B :=
    (norm_indicator_le_norm_self _ _).trans
      ((backward_bound _ _ _ z).trans (G.slice_bound s))
  have hJ := op.time_average (K := fun s => after r (G.kernel s)) (fun s _ =>
    (good_after (backward_good s.toNNReal s (G.slice s)) r).1)
    hK (after_right r G) (residual_ae op h r G) ha
  rw [after_average] at hJ
  refine ⟨hJ.1,?_⟩
  filter_upwards [h.cadlag,hJ.2,weak_pair_root h T] with ω hw he hp
  obtain ⟨B,hB⟩ := G.path_bound hw T
  have sub : Ioc (r:ℝ) (T:ℝ) ⊆ Ioc (0:ℝ) (T:ℝ) := Ioc_subset_Ioc_left r.coe_nonneg
  have h1 := (integrableOn_of_right_bounded (fun s _ => G.path_right hw s) hB).mono_set sub
  have h2 := (integrableOn_of_right_bounded (T := T)
    (fun _ _ => (pair_cont r G (X r ω)).continuousWithinAt)
    (fun s _ => Clock.pairing_bound (shifted_bound r G s) (X r ω))).mono_set sub
  have hh : G.observe u ω =ᵐ[volume.restrict (Ioc (r:ℝ) T)]
      fun s => pair (X s.toNNReal ω) (G.slice s) :=
    (ae_restrict_of_ae_restrict_of_subset sub hp).mono fun s hs => (hs (G.slice s)).symm
  change J (after r (G.potential T)) ω = ∫ s in Ioc (0:ℝ) T, residual X r G s ω at he
  rw [residual_eq,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,
    max_eq_right r.coe_nonneg,integral_sub h1 h2] at he
  rw [integral_congr_ae hh,he,add_sub_cancel]

end Unified.Theory15.AfterCut

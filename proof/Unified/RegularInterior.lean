import Unified.RegularLift
import Unified.RegularTrace
import Unified.RegularPerturb

/-! A local spacetime moment bound on every positive time strip.
The constants may depend on both the stopped energy and the initial mass. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Shift Clock Gaussian Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {a j q γ : ℝ}

open HeatStart Shift.Endpoint
variable {D T : ℝ≥0} {x z ε δ H : ℝ} {n : ℕ}


variable [IsProbabilityMeasure P] {C : ℝ≥0∞} {α : ℝ}

theorem value_to_conv (h : RandomPaths P F α ξ X u) (hs : TypicalDelay P X)
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hj : 0 < j) (hjq : j ≤ q)
    (hτ : IsStoppingTime F (limitStop ξ u j n)) (hC : C < ∞)
    (hv : ValueBound P (limitStop ξ u j n) ξ X u D a j q C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ (D:ℝ) →
      source P (limitStop ξ u j n) u j D p ≤
        B * (1 + conv (kernel a) (source P (limitStop ξ u j n) u j D) p) := by
  let τ' := limitStop ξ u j n
  let G := source P τ' u j D
  have hm : Measurable G := source_measurable h.predictable hτ _ _
  have hi : (∫⁻ p, G p) < ∞ :=
    (limitStop_bound h.predictable hj.le hτ D).trans_lt (by simp)
  have hu := conv_lag (L:=(D:ℝ)+2) (by positivity) ha ha2 hm hi
  obtain ⟨B,hB,hb⟩ := perturb (P:=P) hj hjq hC
    (show 0 ≤ (Real.sqrt δ)⁻¹ * n by positivity)
  refine ⟨B,hB,?_⟩
  filter_upwards [trace_le h hs τ' hj, hu] with p hp hl hd he
  have ht := hδ.trans_le hd
  have hS : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ) := ⟨ht,he⟩
  rw [source,indicator_of_mem hS]
  let L := fun k => conv (backwardCut ((D:ℝ)+2) a) G (p + (lag k,0))
  have hmono : Monotone (fun y : ℝ≥0∞ => B * (1+y)) := by
    intro i k hik
    exact mul_le_mul_right (add_le_add le_rfl hik) _
  have hc : Continuous (fun y : ℝ≥0∞ => B * (1+y)) :=
    (ENNReal.continuous_const_mul hB.ne).comp (continuous_const_add (1:ℝ≥0∞))
  refine (hp ht).trans (le_trans ?_ (hmono hl))
  refine le_trans ?_ (hmono.map_liminf_of_continuousAt (F:=atTop) L hc.continuousAt).symm.le
  refine liminf_le_liminf ?_
  filter_upwards with k
  have hT := Real.toNNReal_le_iff_le_coe.mpr he
  have hv' := hv p.1.toNNReal hT _ (lag_mem k) p.2
  refine hb _ (fun ω => evolve (ξ ω) (↑p.1.toNNReal + lag k) p.2)
    _ _ (F.le _ _ (hτ.measurableSet_ge _)) ?_ ?_
  · intro ω hw
    refine evolve_mass_le (initial_le (Real.toNNReal_pos.mpr ht) hw) hδ ?_ _
    rw [Real.coe_toNNReal _ ht.le]
    exact hd.trans (le_add_of_nonneg_right (lag_mem k).1.le)
  · refine hv'.trans (mul_le_mul_right (add_le_add le_rfl ?_) _)
    have hk := smooth_clock (P:=P) (τ:=τ') (u:=u) (j:=j) hT (lag_mem k) a p.2
    rw [Real.coe_toNNReal _ ht.le,Prod.mk.eta] at hk
    exact hk

theorem interior (h : RandomPaths P F α ξ X u) (hs : TypicalDelay P X)
    (hD : 0 < D) (ha : 1 ≤ a) (ha2 : a ≤ 2) (hj : 0 < j) (hjq : j ≤ q)
    (hτ : IsStoppingTime F (limitStop ξ u j n)) (hC : C < ∞)
    (hv : ValueBound P (limitStop ξ u j n) ξ X u D a j q C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ᵐ p ∂volume, δ ≤ p.1 → p.1 ≤ (D:ℝ) →
      moment P (limitStop ξ u j n) u j p ≤ A := by
  obtain ⟨A,hA,hh⟩ := strip_bound (NNReal.coe_pos.mpr hD) ha ha2
    (source_measurable h.predictable hτ j D)
    ((limitStop_bound h.predictable hj.le hτ _).trans_lt (by simp))
    (value_to_conv h hs ha ha2 hj hjq hτ hC hv) δ hδ
  refine ⟨A,hA,?_⟩
  filter_upwards [hh] with p hp hl hu
  have hS : p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) (D:ℝ) := ⟨hδ.trans_le hl,hu⟩
  simpa only [source,indicator_of_mem hS] using hp hl hu

end Unified.Regular

import L43.R2Entry
import Unified.TimeRestart
import Unified.MildShiftPRM

/-! Translate output atoms and the observation strip by the very same cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open scoped Unified.Conv
set_option maxHeartbeats 1200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T s h l : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {ξ ν : Ω → FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

abbrev rel (l : ℝ≥0) (v : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) := v (l+s)
abbrev tr (r : ℝ) (p : ℝ × ℝ) := (r,(0:ℝ))+p

theorem mp (r : ℝ) : MeasurePreserving (tr r) volume volume :=
  measurePreserving_add_left _ (r,(0:ℝ))

def move (r : ℝ) : Space →ₗᵢ[ℝ] Space :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (mp r)

theorem move_ae (r : ℝ) (x : Space) :
    ⇑(move r x) =ᵐ[volume] fun p => x (tr r p) :=
  Lp.coeFn_compMeasurePreserving x (mp r)

theorem move_cancel (r : ℝ) (x : Space) : move r (move (-r) x) = x := by
  apply Lp.ext
  filter_upwards [move_ae r (move (-r) x),(mp r).quasiMeasurePreserving.ae (move_ae (-r) x)]
    with p h1 h2
  exact h1.trans (h2.trans (by simp [tr,← add_assoc,show ((0:ℝ),(0:ℝ)) = (0:ℝ × ℝ) from rfl]))

theorem move_inner (r : ℝ) (x y : Space) : ⟪move (-r) x,y⟫ = ⟪x,move r y⟫ := by
  rw [← (move r).inner_map_map (move (-r) x) y,move_cancel]

theorem move_atom (l s h : ℝ≥0) (y : ℝ) :
    move l (Conv.atom (l+h) (l+s) y) = Conv.atom h s y := by
  apply Lp.ext
  filter_upwards [move_ae l (Conv.atom (l+h) (l+s) y),
    (mp l).quasiMeasurePreserving.ae (Conv.atom_ae (l+h) (l+s) y),Conv.atom_ae h s y]
    with p h1 h2 h3
  refine h1.trans (h2.trans ?_)
  simp [h3,tr,add_sub_add_left_eq_sub]

theorem strip_translate (l h : ℝ≥0) : MeasurePreserving (tr (l:ℝ)) (Clock.spaceTime h)
    ((volume : Measure (ℝ × ℝ)).restrict (Prod.fst ⁻¹' Ioc (l:ℝ) (l+h))) := by
  have H := (mp l).restrict_preimage
    (show MeasurableSet (Prod.fst ⁻¹' Ioc (l:ℝ) ((l:ℝ)+h) : Set (ℝ × ℝ)) from
      measurable_fst measurableSet_Ioc)
  rw [spaceTime_eq]
  have he : tr (l:ℝ) ⁻¹' (Prod.fst ⁻¹' Ioc (l:ℝ) ((l:ℝ)+h) : Set (ℝ × ℝ)) =
      Prod.fst ⁻¹' Ioc (0:ℝ) h := by
    ext p
    simp [tr]
  rw [he] at H
  exact H

theorem strip_eq (l h : ℝ≥0) :
    ∀ᵐ p ∂Clock.spaceTime h, l < (tr l p).1 ∧
      (tr l p).1.toNNReal = l + p.1.toNNReal := by
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have h0 : 0 < p.1 := hp.1
  refine ⟨lt_add_of_pos_right _ h0,?_⟩
  apply NNReal.eq
  simp [tr,Real.coe_toNNReal _ h0.le,Real.coe_toNNReal _ (add_nonneg l.coe_nonneg h0.le)]

theorem transfer (l h : ℝ≥0) {p : ℝ × ℝ → Prop}
    (he : ∀ᵐ q ∂Clock.spaceTime (l+h), p q) :
    ∀ᵐ q ∂Clock.spaceTime h, p (tr l q) := by
  apply (strip_translate l h).quasiMeasurePreserving.ae
  rw [spaceTime_eq,NNReal.coe_add] at he
  exact ae_mono (Measure.restrict_mono_set _ (preimage_mono
    (Ioc_subset_Ioc_left l.coe_nonneg))) he

theorem heat_translate (l s h : ℝ≥0) (x : ℝ) (φ : ℝ → ℝ) :
    heatTest (l+h) φ (l+s,x) = heatTest h φ (s,x) := by
  simp [heatTest,backwardTest,add_sub_add_left_eq_sub]

theorem zero_before {g : Ω × Point → ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hj : Compensated D g J) (hz : ∀ z, z.2.1 ≤ l → g z = 0) :
    ∀ᵐ ω ∂P, J l ω = 0 := by
  have h := hj.after l
  have e : (futureSet l univ).indicator g = g := by
    funext z
    by_cases ht : l < z.2.1
    · exact indicator_of_mem (show z ∈ futureSet l univ from ⟨ht,trivial⟩) _
    · rw [indicator_of_notMem (show z ∉ futureSet l univ from fun hh => ht hh.1) _,hz z (le_of_not_gt ht)]
  rw [e] at h
  filter_upwards [hj.unique h] with ω he
  simpa only [min_self,sub_self] using he l

end Unified.Theory11.Restart43

#print axioms Unified.Theory11.Restart43.move_atom
#print axioms Unified.Theory11.Restart43.transfer

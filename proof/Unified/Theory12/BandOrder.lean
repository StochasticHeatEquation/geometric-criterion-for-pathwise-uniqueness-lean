import Unified.Theory12.FirstBand

noncomputable section
open MeasureTheory Filter Topology SheTheorem Set TopologicalSpace
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12

variable {ι : Type*} [Fintype ι] {d x y : ι → ℝ≥0 → ℝ} {a t T : ℝ≥0} {l : ℝ}

def StepBound (l : ℝ) (T : ℝ≥0) (d x y : ι → ℝ≥0 → ℝ) : Prop :=
  ∀ i (a b : ℝ≥0), a ≤ b → b ≤ T → ∀ δ : ℝ, 0 < δ →
    (∀ u ∈ Icc a b, 0 ≤ d i u ∧ ∀ j, d j u ≤ δ) →
    d i b - d i a ≤ ((b:ℝ) - a) * (δ/l^2) +
      ((x i b - x i a) - (y i b - y i a))

theorem short_order (hl : 0 < l) (hc : ∀ i, Continuous (d i))
    (he : StepBound l T d x y) (hq : ∃ᶠ k in atTop, ∀ i, quietBand T (d i) (x i) (y i) k)
    (ha : ∀ i, d i a ≤ 0) (hat : a ≤ t) (ht : t ≤ T) (hs : (t:ℝ) - a ≤ l^2/4) :
    ∀ i, d i t ≤ 0 := by
  intro j
  by_contra! hj
  obtain ⟨k,hk,hk'⟩ := (hq.and_eventually (width_lim.eventually (gt_mem_nhds hj))).exists
  obtain ⟨i,r,s,hr,hr',hs',hgap,hbox⟩ := first_band hc ha hat ht ⟨j,hk'.le⟩
  have hb := he i _ _ hr.1 hr.2.1 _ (width_pos k) hbox
  have hn := hk i r s hr
  dsimp only at hn
  have htime : (denseSeq ℝ≥0 s : ℝ) - denseSeq ℝ≥0 r ≤ l^2/4 := by
    exact (sub_le_sub (NNReal.coe_le_coe.mpr hs') (NNReal.coe_le_coe.mpr hr')).trans hs
  have hmul := mul_le_mul_of_nonneg_right htime (div_nonneg (width_pos k).le (sq_nonneg l))
  rw [show l^2/4 * (width k/l^2) = width k/4 by field_simp] at hmul
  linarith

theorem path_order (hl : 0 < l) (hc : ∀ i, Continuous (d i))
    (he : StepBound l T d x y) (hq : ∃ᶠ k in atTop, ∀ i, quietBand T (d i) (x i) (y i) k)
    (hz : ∀ i, d i 0 ≤ 0) :
    ∀ t ≤ T, ∀ i, d i t ≤ 0 := by
  let h := (l^2/4).toNNReal
  have hp : 0 < h := Real.toNNReal_pos.mpr (by positivity)
  have hstep (m : ℕ) : ∀ t ≤ T, t ≤ (m:ℝ≥0)*h → ∀ i, d i t ≤ 0 := by
    induction m with
    | zero =>
      intro t _ ht
      simp only [Nat.cast_zero,zero_mul,nonpos_iff_eq_zero] at ht
      exact ht.symm ▸ hz
    | succ m ih =>
      intro t ht ht'
      by_cases hm : t ≤ (m:ℝ≥0)*h
      · exact ih t ht hm
      have ha := le_of_not_ge hm
      apply short_order hl hc he hq (ih _ (ha.trans ht) le_rfl) ha ht
      rw [Nat.cast_succ,add_mul,one_mul,add_comm] at ht'
      have hb := sub_le_iff_le_add.mpr (NNReal.coe_le_coe.mpr ht')
      exact hb.trans (le_of_eq (Real.coe_toNNReal _ (by positivity)))
  intro t ht
  obtain ⟨m,hm⟩ := exists_nat_ge (t/h)
  exact hstep m t ht ((div_le_iff₀ hp).mp hm)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

/-- Comparison through thin excursions. This proof uses neither an Itô
formula nor any moment of the unlocalized solutions. -/
theorem band_order (rule : GridStopRule W) (sq : SquareRule P F)
    {U V L : ι → ℝ≥0 → Ω → ℝ} (hl : 0 < l) (h : ∀ i, CoupledSite W (U i) (V i) (L i))
    (he : ∀ᵐ ω ∂P, StepBound l T (fun i s => U i s ω) (fun i s => V i s ω) (fun i s => L i s ω))
    (hz : ∀ᵐ ω ∂P, ∀ i, U i 0 ω ≤ 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i, U i t ω ≤ 0 := by
  filter_upwards [quiet_scales rule sq h T,he,hz] with ω hw ha hb
  exact path_order hl (fun i => (h i).2.1 ω) ha hw hb

end Unified.Theory12

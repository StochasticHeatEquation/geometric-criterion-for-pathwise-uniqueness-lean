import SiteBrownian

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {μ : Measure ℝ} {X Y J : ℝ≥0 → Ω → sites n → ℝ} {T : ℝ}
    {t : ℝ≥0} {B : ℝ × Ω × ℝ → ℝ} {M : ℝ → Ω → sites n → ℝ}

def sourceRead (M : ℝ → Ω → sites n → ℝ) (t : ℝ≥0) (i j : sites n) (ω : Ω) :=
  (1 : Matrix (sites n) (sites n) ℝ) i j * M t ω j +
    ∫ s in (0:ℝ)..(t:ℝ), flux n (t-s) i j * M s ω j

def back (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (t : ℝ≥0) (i j : sites n)
    (s : ℝ≥0) (ω : Ω) :=
  semigroup n (t-s) i j * coefficient ξ γ X j s ω

theorem back_moment (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) {i j : sites n}
    (h : MomentPath P t (fun s ω => X s ω j)) :
    MomentPath P t (back ξ γ X t i j) :=
  (coefficient_moment hξ hg hg' h).mul ((entry_cont i j).comp
    (continuous_const.sub NNReal.continuous_coe))

omit [IsProbabilityMeasure P] in
theorem back_ad (ξ γ : ℝ) {i j : sites n} (h : Adapted F (fun s ω => X s ω j)) :
    Adapted F (back ξ γ X t i j) :=
  fun s => measurable_const.mul (coefficient_ad ξ γ h s)

theorem driven_source (d : AllDriven W μ B X J) (mb : Measurable B)
    (t : ℝ≥0) (i j : sites n) :
    Reads W (sourceRead (fun s => J s.toNNReal) t i j)
      (fun z => semigroup n (t-z.1) i j * before t z.1 (tileIn j B z)) := by
  have hj : Measurable (fun p : ℝ × Ω => J p.1.toNNReal p.2 j) :=
    ((continuous_pred (d.cad j) (fun w => d.cc w j)).mono (predictable_le_ambient F) le_rfl).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hB : Measurable (tileIn j B) := by
    unfold tileIn Set.indicator
    exact Measurable.ite (measurable_snd.snd (show MeasurableSet (tile n j.val)
      from measurableSet_Ico)) (mb.div_const _) measurable_const
  exact primitive_read i j t.coe_nonneg (M := fun s ω => J s.toNNReal ω j) hj hB (d.noise j)

theorem driven_sum (d : AllDriven W μ B X J) (mb : Measurable B)
    (t : ℝ≥0) (i : sites n) :
    (fun ω => X t ω i - (semigroup n t *ᵥ seed n μ) i) =ᵐ[P]
      (fun ω => ∑ j, sourceRead (fun s => J s.toNNReal) t i j ω) := by
  have h := d.response (T := t) mb (t := t) ⟨t.coe_nonneg,le_rfl⟩ i
  simp only [Real.toNNReal_coe] at h
  exact reads_unique h (reads_sum Finset.univ _ _ (driven_source d mb t i))

theorem driven_band (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (d : AllDriven W μ (burn T ξ γ (cellField Y)) X J)
    (mb : Measurable (burn T ξ γ (cellField Y))) (ht : (t:ℝ) ≤ T) (i j : sites n) :
    Reads W (sourceRead (fun s => J s.toNNReal) t i j)
      (band (spatial (whiteModel hn hξ hg hg') j) t (back ξ γ Y t i j)) := by
  refine reads_congr (driven_source d mb t i j) EventuallyEq.rfl ?_
  filter_upwards [noise_ne P 0] with z hz
  have e : (spatial (whiteModel hn hξ hg hg') j).carrier = tile n j.val :=
    zone_tile hn _ _ hξ hg hg' j
  by_cases hs : z.1 ∈ Ico (0:ℝ) t
  · have hs' : z.1 ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_ne hs.1 (Ne.symm hz),hs.2.trans_le ht⟩
    have hh : (t:ℝ) - (z.1.toNNReal:ℝ) = t-z.1 := by rw [Real.coe_toNNReal _ hs.1]
    by_cases hy : z.2.2 ∈ tile n j.val
    · have hj := (tile_iff hn _ _).mp hy
      simp only [band,before,back,coefficient,tileIn,e,ite_eq_left hs,indicator_of_mem hy,
        burn,frame_value,ite_eq_left hs',cellField,stair_inside (i := j) hj,hh]
      ring
    · simp [band,before,tileIn,e,hy,hs]
  · simp [band,before,hs]

theorem law_sum (h : CellLaw W μ T ξ γ X M) (ht : (t:ℝ) ≤ T) (i : sites n) :
    (fun ω => X t ω i - (semigroup n t *ᵥ seed n μ) i) =ᵐ[P]
      (fun ω => ∑ j, sourceRead M t i j ω) := by
  have hr := cell_variation h (t := t) ⟨t.coe_nonneg,ht⟩ i
  simp only [Real.toNNReal_coe] at hr
  exact reads_unique hr (reads_sum Finset.univ _ _ (fun j =>
    primitive_read i j t.coe_nonneg (M := fun s ω => M s ω j) (h.measurable j)
      (block_meas h j) (h.noise j)))

theorem law_band (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : CellLaw W μ T ξ γ X M) (ht : (t:ℝ) ≤ T) (i j : sites n) :
    Reads W (sourceRead M t i j)
      (band (spatial (whiteModel hn hξ hg hg') j) t (back ξ γ X t i j)) := by
  refine reads_congr (primitive_read i j t.coe_nonneg (M := fun s ω => M s ω j)
    (h.measurable j) (block_meas h j) (h.noise j)) EventuallyEq.rfl ?_
  apply ae_of_all
  intro z
  have e : (spatial (whiteModel hn hξ hg hg') j).carrier = tile n j.val :=
    zone_tile hn _ _ hξ hg hg' j
  by_cases hs : z.1 ∈ Ico (0:ℝ) t
  · have hs' : z.1 ∈ Ico (0:ℝ) T := ⟨hs.1,hs.2.trans_le ht⟩
    have hh : (t:ℝ) - (z.1.toNNReal:ℝ) = t-z.1 := by rw [Real.coe_toNNReal _ hs.1]
    by_cases hy : z.2.2 ∈ tile n j.val
    · simp only [band,before,blockNoise,back,coefficient,e,ite_eq_left hs,indicator_of_mem hy,
        ite_eq_left hs',hh]
      ring
    · simp [band,before,blockNoise,e,hy,hs]
  · simp [band,before,hs]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.driven_sum
#print axioms Unified.Theory12.DC30.driven_sum
#check Unified.Theory12.DC30.driven_band
#print axioms Unified.Theory12.DC30.driven_band
#check Unified.Theory12.DC30.law_sum
#print axioms Unified.Theory12.DC30.law_sum
#check Unified.Theory12.DC30.law_band
#print axioms Unified.Theory12.DC30.law_band

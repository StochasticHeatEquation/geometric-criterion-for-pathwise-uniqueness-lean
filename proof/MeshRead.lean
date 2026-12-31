import BlockRead

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def meshSample (k : ℕ) (s : ℝ) := meshTime k (meshFloor k s.toNNReal)

def band (D : SpatialCell) (b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (z : ℝ × Ω × ℝ) :=
  before b z.1 (D.carrier.indicator (fun _ => H z.1.toNNReal z.2.1) z.2.2)

def meshBand (D : SpatialCell) (b : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (k : ℕ) (z : ℝ × Ω × ℝ) :=
  before b z.1 (D.carrier.indicator (fun _ => H (meshSample k z.1) z.2.1) z.2.2)

def stepPay (W : WhiteNoise P F) (D : SpatialCell) (H : ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (ω : Ω) := H a ω * W.value (D.rectangle a b) ω

def meshPay (W : WhiteNoise P F) (D : SpatialCell) (H : ℝ≥0 → Ω → ℝ)
    (k : ℕ) (b : ℝ≥0) (ω : Ω) :=
  (∑ j ∈ Finset.range (meshFloor k b), stepPay W D H (meshTime k j) (meshTime k (j+1)) ω) +
    stepPay W D H (meshTime k (meshFloor k b)) b ω

theorem band_split (P : Measure Ω) [IsProbabilityMeasure P] (D : SpatialCell)
    (H : ℝ≥0 → Ω → ℝ) {k j : ℕ} {b : ℝ≥0} (h₁ : meshTime k j ≤ b)
    (h₂ : b ≤ meshTime k (j+1)) :
    meshBand D b H k =ᵐ[planeNoise P] fun z => meshBand D (meshTime k j) H k z +
      slice D (meshTime k j) b (H (meshTime k j)) z := by
  filter_upwards [noise_ne P (meshTime k j),noise_ne P b] with z h h'
  have h₀ := (meshTime k j).coe_nonneg
  have hab := NNReal.coe_le_coe.mpr h₁
  by_cases hl : z.1 ∈ Ico (0:ℝ) (meshTime k j)
  · have hb : z.1 ∈ Ico (0:ℝ) b := ⟨hl.1,hl.2.trans_le hab⟩
    have hn : z.1 ∉ Ioc (meshTime k j : ℝ) b := fun hz => hl.2.not_ge hz.1.le
    simp only [meshBand,before,slice,ite_eq_left hb,ite_eq_left hl,ite_eq_right hn,add_zero]
  by_cases hb : z.1 ∈ Ico (0:ℝ) b
  · have hr : (meshTime k j : ℝ) ≤ z.1 := le_of_not_gt fun he => hl ⟨hb.1,he⟩
    have hy : z.1 ∈ Ioc (meshTime k j : ℝ) b := ⟨lt_of_le_of_ne hr (Ne.symm h),hb.2.le⟩
    have he := mesh_index hr (hb.2.trans_le (NNReal.coe_le_coe.mpr h₂))
    simp only [meshBand,before,slice,ite_eq_left hb,ite_eq_right hl,ite_eq_left hy,zero_add,meshSample,he]
  · have ht : z.1 ∉ Ioc (meshTime k j : ℝ) b :=
      fun hz => hb ⟨h₀.trans hz.1.le,lt_of_le_of_ne hz.2 h'⟩
    simp only [meshBand,before,slice,ite_eq_right hb,ite_eq_right hl,ite_eq_right ht,add_zero]

theorem mesh_reads (W : WhiteNoise P F) (D : SpatialCell) {H : ℝ≥0 → Ω → ℝ}
    (hm : Adapted F H) (k : ℕ) (t : ℝ≥0) (hi : ∀ s ≤ t, MemLp (H s) 2 P) :
    Reads W (meshPay W D H k t) (meshBand D t H k) := by
  have h (u : ℕ) (hu : meshTime k u ≤ t) :
      Reads W (fun ω => ∑ j ∈ Finset.range u, stepPay W D H (meshTime k j) (meshTime k (j+1)) ω)
        (meshBand D (meshTime k u) H k) := by
    induction u with
    | zero =>
      refine reads_congr (reads_zero W) (ae_of_all _ fun ω => by simp) ?_
      exact ae_of_all _ fun z => by simp [meshBand,before,meshTime]
    | succ u ih =>
      have hle := mesh_mono k (Nat.le_succ u)
      refine reads_congr (reads_add (ih (hle.trans hu))
        (slice_reads W D hle (hm _) (hi _ (hle.trans hu)))) ?_ (band_split P D H hle le_rfl)
      exact ae_of_all _ fun ω => by simp only [Finset.sum_range_succ,stepPay]
  obtain ⟨h₁,h₂⟩ := mesh_bracket k t
  exact reads_congr (reads_add (h _ h₁) (slice_reads W D h₁ (hm _) (hi _ h₁))) 
    EventuallyEq.rfl (band_split P D H h₁ h₂.le)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.band_split
#print axioms Unified.Theory12.DC30.band_split
#check Unified.Theory12.DC30.mesh_reads
#print axioms Unified.Theory12.DC30.mesh_reads

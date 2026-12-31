import Unified.Local16.CutMassTail
import Unified.RenewGrid

open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {q B C K : ℝ}

theorem cut_mass_tail_event (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂Q, IsCadlag (massDifference X Y w))
    (cut : CutMassTailBound Q F X Y q B C) {r : ℝ≥0} (hr : r ≤ 2) (hk : B < K)
    {G : Set Ω} (hG : MeasurableSet[F r] G) (sub : G ⊆ massCap X Y r B) :
    Q (G ∩ massExceeds X Y r 2 K) ≤ ENNReal.ofReal (2*C*K^(1-q)) * Q G := by
  obtain ⟨E,em,ee⟩ := massExceeds_countable (K := K) ad cad hr
  have me := F.le 2 _ em
  have mg := F.le r _ hG
  have eq : G ∩ massExceeds X Y r 2 K =ᵐ[Q] G ∩ E := by
    filter_upwards [ee] with w hw
    simp only [mem_inter_iff,hw]
  have same : (massExceeds X Y r 2 K).indicator (fun _ => (1:ℝ≥0∞)) =ᵐ[Q]
      E.indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [ee] with w hw
    by_cases h : w ∈ E
    · simp [h,hw.mpr h]
    · simp [h,show w ∉ massExceeds X Y r 2 K from fun h' => h (hw.mp h')]
  rw [measure_congr eq,← setLIntegral_const]
  rw [inter_comm G E,← Measure.restrict_apply me,← one_mul ((Q.restrict G) E),← setLIntegral_const,← lintegral_indicator me,
    ← setLIntegral_condLExp (F.le r) Q _ hG]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (cut r hr K hk),ae_restrict_of_ae (condLExp_congr_ae (mΩ:=F r) same),
    ae_restrict_mem mg] with w h he hw
  exact he ▸ (h (sub hw)).2

theorem finite_stop_tail (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂Q, IsCadlag (massDifference X Y w))
    (cut : CutMassTailBound Q F X Y q B C) (hk : B < K)
    {ρ : Ω → ℝ≥0} (stop : IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0)))
    {S : Set ℝ≥0} (cnt : S.Countable) (rng : range ρ ⊆ S)
    (bound : ∀ t ∈ S, t ≤ 2) :
    Q {w | w ∈ massCap X Y (ρ w) B ∧ w ∈ massExceeds X Y (ρ w) 2 K}
      ≤ ENNReal.ofReal (2*C*K^(1-q)) := by
  classical
  letI : Countable S := cnt.to_subtype
  let G (r : S) : Set Ω := {w | ρ w = r.val} ∩ massCap X Y r.val B
  have gm (r : S) : MeasurableSet[F r.val] (G r) := by
    apply MeasurableSet.inter
    · have cr : (range (fun w => (ρ w : WithTop ℝ≥0))).Countable := (cnt.image WithTop.some).mono (by rintro _ ⟨w,rfl⟩; exact ⟨ρ w,rng (mem_range_self _),rfl⟩)
      simpa only [WithTop.coe_inj] using stop.measurableSet_eq_of_countable_range cr r.val
    · exact massCap_meas ad
  have ge : {w | w ∈ massCap X Y (ρ w) B ∧ w ∈ massExceeds X Y (ρ w) 2 K}
      = ⋃ r : S, G r ∩ massExceeds X Y r.val 2 K := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,G]
    refine ⟨fun hw => ⟨⟨ρ w,rng (mem_range_self _)⟩,⟨rfl,hw.1⟩,hw.2⟩,?_⟩
    rintro ⟨r,⟨he,ha⟩,ht⟩
    simpa only [he] using And.intro ha ht
  have disj : Pairwise (fun x y => Disjoint (G x) (G y)) := by
    intro x y h
    apply disjoint_left.mpr
    rintro w ⟨hx,_⟩ ⟨hy,_⟩
    exact h (Subtype.ext (hx.symm.trans hy))
  rw [ge]
  calc
    _ ≤ ∑' r : S, Q (G r ∩ massExceeds X Y r.val 2 K) := measure_iUnion_le _
    _ ≤ ∑' r : S, ENNReal.ofReal (2*C*K^(1-q)) * Q (G r) :=
      ENNReal.tsum_le_tsum fun r => cut_mass_tail_event ad cad cut (bound r r.property) hk (gm r) inter_subset_right
    _ = ENNReal.ofReal (2*C*K^(1-q)) * Q (⋃ r : S, G r) := by
      rw [measure_iUnion disj (fun r => F.le _ _ (gm r)),ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (2*C*K^(1-q)) := by
      calc
        _ ≤ ENNReal.ofReal (2*C*K^(1-q))*1 := mul_le_mul_right (prob_le_one) _
        _ = _ := mul_one _
end Unified.Local16
#print axioms Unified.Local16.finite_stop_tail

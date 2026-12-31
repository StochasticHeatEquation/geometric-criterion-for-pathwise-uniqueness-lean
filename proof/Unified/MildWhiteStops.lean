import Unified.MildWhiteShift

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable)

theorem box_after (r : ℝ≥0) (A : NoiseSet) : ∀ p ∈ (box r A).carrier, (r:ℝ) < p.1 := by
  rintro _ ⟨p,hp,rfl⟩
  exact lt_add_of_pos_right _ hp.2

omit m in
theorem future_samples (w : NoiseSet → Ω → ℝ) (s : ℝ≥0) :
    futureNoise w s = MeasurableSpace.comap (samples w
      (fun i : laterBox s => i.val)) inferInstance := by
  unfold futureNoise MeasurableSpace.pi
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  rfl

include hτ hc

omit hτ hc in
def stoppedSample (τ : Ω → ℝ≥0) (A : NoiseSet) (ω : Ω) := W.value (box (τ ω) A) ω

theorem sample_meas (A : NoiseSet) : Measurable (stoppedSample W τ A) :=
  split_meas hτ hc (Y := fun r => W.value (box r A)) (fun _ => W.measurable _)

theorem sample_factor {ι : Type*} (A : ι → NoiseSet) {s : ℝ≥0}
    (h : ∀ r i, ∀ p ∈ (box r (A i)).carrier, ((r+s:ℝ≥0):ℝ) < p.1)
    {B : Set Ω} (hB : MeasurableSet[filtration hτ s] B) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (B ∩ samples (stoppedSample W τ) A ⁻¹' S) =
      P B * P (samples W.value A ⁻¹' S) := by
  have hm := (filtration hτ).le s _ hB
  have hx : Measurable (samples (stoppedSample W τ) A) :=
    measurable_pi_iff.mpr fun _ => sample_meas W hτ hc _
  rw [sum_slices hτ hc (MeasurableSet.inter hm (hx hS)),sum_slices hτ hc (A:=B) hm,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro r
  let Y := samples (white W r.val).value A
  let Z := W.value
  have hy : Measurable[futureNoise W.value (r.val+s)] Y := by
    let : MeasurableSpace Ω := futureNoise W.value (r.val+s)
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun C : laterBox (r.val+s) =>
      MeasurableSpace.comap (Z C.val) inferInstance) ⟨_,h r.val i⟩
  have heq : B ∩ samples (stoppedSample W τ) A ⁻¹' S ∩ {ω | τ ω = r.val} =
      (B ∩ {ω | τ ω = r.val}) ∩ Y ⁻¹' S := by
    ext ω
    by_cases hr : τ ω = r.val
    · have he : samples (stoppedSample W τ) A ω = Y ω := by
        funext i
        change W.value (box (τ ω) (A i)) ω = _
        rw [hr]; rfl
      simp [hr,he]
    simp [hr]
  rw [heq, (Indep_iff _ _ _).mp (W.future _) _ _ (slice_past hτ hB r.val) (hy hS)]
  have he := congrArg (fun ν : Measure (ι → ℝ) => ν S) (white_joint (white W r.val) W A)
  rw [Measure.map_apply (show Measurable Y from measurable_pi_iff.mpr fun _ => (white W r.val).measurable _) hS,
    Measure.map_apply (show Measurable (samples W.value A) from measurable_pi_iff.mpr fun _ => W.measurable _) hS] at he
  exact congrArg (P (B ∩ {ω | τ ω = r.val}) * ·) he

theorem sample_law {ι : Type*} (A : ι → NoiseSet) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    P (samples (stoppedSample W τ) A ⁻¹' S) = P (samples W.value A ⁻¹' S) := by
  have he := sample_factor W hτ hc A (s:=0)
    (fun r i => by simpa using box_after r (A i)) (B:=univ) MeasurableSet.univ hS
  simpa only [univ_inter, measure_univ, one_mul] using he

theorem sample_future (s : ℝ≥0) :
    Indep (filtration hτ s) (futureNoise (stoppedSample W τ) s) P := by
  rw [future_samples,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  rw [sample_law W hτ hc _ hS]
  refine sample_factor W hτ hc _ ?_ hB hS
  exact fun r i => box_future r s _ i.property


def stoppedWhite (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hc : (range τ).Countable) : WhiteNoise P (filtration hτ) where
  value := stoppedSample W τ
  measurable := sample_meas W hτ hc
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n A c
    refine ⟨v,hv,?_⟩
    rw [← he]
    ext S hS
    rw [Measure.map_apply (show Measurable (fun ω => ∑ i, c i * stoppedSample W τ (A i) ω) from
          Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (sample_meas W hτ hc (A i))) hS,
        Measure.map_apply (show Measurable (fun ω => ∑ i, c i * W.value (A i) ω) from
          Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable (A i))) hS]
    have hm : Measurable (fun x : Fin n → ℝ => ∑ i, c i * x i) := by fun_prop
    exact sample_law W hτ hc A (hm hS)
  past s A h := split_past hτ hc (Y := fun r => W.value (box r A)) s
    (fun r => box_past W r s A h)
  future := sample_future W hτ hc

theorem white_initial :
    Indep hτ.measurableSpace (MeasurableSpace.comap
      (samples (stoppedWhite W hτ hc).value id) inferInstance) P := by
  rw [← zero hτ,Indep_iff]
  intro B V hB hV
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hV
  change P (B ∩ samples (stoppedSample W τ) id ⁻¹' S) =
    P B * P (samples (stoppedSample W τ) id ⁻¹' S)
  rw [sample_law W hτ hc _ hS]
  exact sample_factor W hτ hc id (s:=0) (fun r i => by simpa using box_after r i) hB hS

end Unified.Shift

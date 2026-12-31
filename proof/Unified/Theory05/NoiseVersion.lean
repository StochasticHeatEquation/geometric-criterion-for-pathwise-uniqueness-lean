import Unified.Theory05.NoiseLaw

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] (V : WhiteNoise Q F)

theorem bounded_read (sc : Scalar W) (hQ : Q ≪ P) (hP : P ≪ Q)
    (hv : V.value = value W K) (B : Fin d → NoiseSet) (i : Fin d) (t : ℝ≥0)
    (ha : ∀ z ∈ (B i).carrier, z.1 ≤ (t:ℝ)) :
    shifted W B K i t =ᵐ[Q] V.value (B i) ∧ shifted W B K i t =ᵐ[P] V.value (B i) := by
  let A := B i
  let U := window A 0 t
  have hx : raw W U = raw W A := by
    apply tendsto_nhds_unique (f := fun _ : ℕ => raw W U) (l := atTop) tendsto_const_nhds
    apply (raw_charge W).exhaust (U := fun _ => U) monotone_const (fun _ => inter_subset_left)
    filter_upwards [positive_time] with z hz h
    exact ⟨0,h,by simpa using lt_of_le_of_ne (A.nonnegTime z h) (Ne.symm hz),ha z h⟩
  have hr : W.value U =ᵐ[P] W.value A := by
    have he : ⇑(raw W U) =ᵐ[P] W.value U := (W.secondMoment U).1.coeFn_toLp
    rw [hx] at he
    exact he.symm.trans (W.secondMoment A).1.coeFn_toLp
  have hc : action K A = action K U := by
    rw [action_eq A t (fun z h hz => False.elim (hz.not_ge (ha z h)))]
    exact funext (pairing_window K A t)
  have heq : shifted W B K i t =ᵐ[Q] V.value (B i) := by
    rw [hv]
    refine (read_window W hQ sc B i t).trans ?_
    apply Filter.Eventually.filter_mono hQ.ae_le
    filter_upwards [hr] with ω h
    exact congrArg₂ (· - ·) h (congrFun hc.symm ω)
  exact ⟨heq,heq.filter_mono hP.ae_le⟩

theorem path_gaussian (sc : Scalar W) (hQ : Q ≪ P)
    (hv : V.value = value W K) (B : Fin d → NoiseSet)
    (hw : WhiteTests (shifted W B K) B F Q) (c : ℕ → Fin d → ℝ)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) {E : Set Ω} (hE : MeasurableSet[F (t 0)] E) :
    ∃ v : ℝ≥0, (v : ℝ) = windowSum B c t n ∧
      (Q.restrict E).map (pathSum (fun i s => V.value (window (B i) 0 s)) c t n) =
        Q E • gaussianReal 0 v := by
  obtain ⟨v,hv',hg⟩ := white_path_gaussian hw c ht n hE
  refine ⟨v,hv',?_⟩
  rw [← hg,hv]
  apply Measure.map_congr
  apply ae_restrict_of_ae
  have hx : ∀ᵐ ω ∂Q, ∀ i k, shifted W B K i (t k) ω = value W K (window (B i) 0 (t k)) ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => read_window W hQ sc B i (t k)
  filter_upwards [hx] with ω h
  simp only [pathSum,increment,h]

#print axioms bounded_read
#print axioms path_gaussian
end Noise
end Theory05.Walsh

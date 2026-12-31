import Unified.MildShiftPRMStops
import SheTheorem.WhiteNoise

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] (W : WhiteNoise P F)

def move (r : ℝ≥0) (A : Set (ℝ × ℝ)) :=
  (((r:ℝ), (0:ℝ)) + ·) '' (A ∩ {p | 0 < p.1})

theorem move_vol (r : ℝ≥0) {A : Set (ℝ × ℝ)} (ha : ∀ p ∈ A, 0 ≤ p.1) :
    volume (move r A) = volume A := by
  rw [move,image_add_left,measure_preimage_add]
  apply measure_congr
  have h : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])
  filter_upwards [h] with p hp
  exact ⟨fun hh => hh.1,fun hh => ⟨hh,lt_of_le_of_ne (ha _ hh) hp.symm⟩⟩

def box (r : ℝ≥0) (A : NoiseSet) : NoiseSet where
  carrier := move r A.carrier
  measurable := by
    rw [move,image_add_left]
    exact (A.measurable.inter (measurableSet_lt measurable_const measurable_fst)).preimage
      (measurable_const.add measurable_id)
  nonnegTime := by
    rintro _ ⟨p,hp,rfl⟩
    exact add_nonneg r.2 (A.nonnegTime _ hp.1)
  finiteVolume := by rw [move_vol r A.nonnegTime]; exact A.finiteVolume

theorem box_gram (r : ℝ≥0) (A B : NoiseSet) :
    volume.real ((box r A).carrier ∩ (box r B).carrier) =
      volume.real (A.carrier ∩ B.carrier) := by
  have he : (box r A).carrier ∩ (box r B).carrier = move r (A.carrier ∩ B.carrier) := by
    simp only [box,move,← image_inter (add_right_injective _)]
    congr 1
    ext; simp; tauto
  rw [he,Measure.real,Measure.real,move_vol r (A:=A.carrier ∩ B.carrier) (fun p h => A.nonnegTime _ h.1)]

abbrev laterBox (s : ℝ≥0) := {A : NoiseSet // ∀ p ∈ A.carrier, (s:ℝ) < p.1}

theorem box_future (r s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, (s:ℝ) < p.1) :
    ∀ p ∈ (box r A).carrier, ((r+s:ℝ≥0):ℝ) < p.1 := by
  rintro _ ⟨p,hp,rfl⟩
  exact add_lt_add_right (ha _ hp.1) _

theorem box_past (r s : ℝ≥0) (A : NoiseSet) (ha : ∀ p ∈ A.carrier, p.1 ≤ (s:ℝ)) :
    Measurable[F (r+s)] (W.value (box r A)) := by
  apply W.past
  rintro _ ⟨p,hp,rfl⟩
  exact add_le_add_right (ha _ hp.1) _

def white (r : ℝ≥0) : WhiteNoise P
    (filtration (τ := fun _ => r) (isStoppingTime_const F r)) where
  value A := W.value (box r A)
  measurable _ := W.measurable _
  gaussian n A c := by
    obtain ⟨v,hv,he⟩ := W.gaussian n (fun i => box r (A i)) c
    exact ⟨v,by simpa only [box_gram] using hv,he⟩
  past s A h := by rw [const]; exact box_past W r s A h
  future s := by
    rw [const]
    refine indep_of_indep_of_le (W.future (r+s)) le_rfl (iSup_le fun A => ?_)
    exact le_iSup (fun B : laterBox (r+s) =>
      MeasurableSpace.comap (W.value B.val) inferInstance) ⟨_,box_future r s _ A.property⟩

variable {G : Filtration ℝ≥0 m} (V : WhiteNoise P G) {ι : Type*}

def samples (w : NoiseSet → Ω → ℝ) (A : ι → NoiseSet) (ω : Ω) := fun i => w (A i) ω

theorem white_finite [Fintype ι] (A : ι → NoiseSet) :
    P.map (samples W.value A) = P.map (samples V.value A) := by
  classical
  apply Measure.ext_of_charFunDual
  ext L : 1
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (show Measurable (samples W.value A) from
      measurable_pi_iff.mpr fun _ => W.measurable _),
    Measure.map_map L.continuous.measurable (show Measurable (samples V.value A) from
      measurable_pi_iff.mpr fun _ => V.measurable _)]
  let e := (Fintype.equivFin ι).symm
  let c (i : Fin (Fintype.card ι)) := L (Pi.single (e i) 1)
  have he (w : NoiseSet → Ω → ℝ) : L ∘ samples w A =
      fun ω => ∑ i, c i * w (A (e i)) ω := by
    ext ω
    change L (samples w A ω) = _
    have hd (x : ι → ℝ) : x = ∑ i, x (e i) • Pi.single (e i) (1:ℝ) := by
      rw [show (∑ i, x (e i) • Pi.single (e i) (1:ℝ)) =
        ∑ i, x i • Pi.single i (1:ℝ) from e.sum_comp (fun i => x i • Pi.single i (1:ℝ))]
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [hd (samples w A ω),map_sum]
    simp only [map_smul,smul_eq_mul,c,samples,mul_comm]
  obtain ⟨v,hv,h⟩ := W.gaussian _ (fun i => A (e i)) c
  obtain ⟨v',hv',h'⟩ := V.gaussian _ (fun i => A (e i)) c
  rw [he,he,h,h',show v = v' from NNReal.eq (hv.trans hv'.symm)]

theorem white_joint (A : ι → NoiseSet) : P.map (samples W.value A) = P.map (samples V.value A) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    P.map (fun ω (j : J) => W.value (A j.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (samples W.value A) from measurable_pi_iff.mpr fun _ => W.measurable _)]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (samples V.value A) from measurable_pi_iff.mpr fun _ => V.measurable _)]
    exact white_finite V W (fun j : J => A j.val)

end Unified.Shift

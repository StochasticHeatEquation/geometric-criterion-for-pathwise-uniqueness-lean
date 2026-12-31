import Unified.Theory14.UsualSource

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type}

/-- Lebesgue time on the entire positive half-line. -/
def allTime : Measure ℝ≥0 :=
  (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal

theorem allTime_past (T : ℝ≥0) : allTime.restrict (Iic T) = Dual.dt T := by
  have he : (Real.toNNReal ⁻¹' Iic T) ∩ Ioi (0 : ℝ) = Ioc 0 (T : ℝ) := by
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Iic,Real.toNNReal_le_iff_le_coe,
      mem_Ioi,mem_Ioc,and_comm]
  rw [allTime,Measure.restrict_map measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_restrict (measurable_real_toNNReal measurableSet_Iic),he,Dual.dt]

instance allTimeSigma : SigmaFinite allTime := by
  refine Measure.sigmaFinite_of_countable (countable_range (fun n : ℕ => Iic (n : ℝ≥0))) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    rw [← Measure.restrict_apply_univ,allTime_past]
    exact measure_lt_top _ _
  · rw [sUnion_range]
    exact eq_univ_of_forall fun t => mem_iUnion.mpr (exists_nat_ge t)

/-- A single intensity for all finite windows. The negative threshold
half-line is discarded when the actual accepted points are selected. -/
def endless (L : Dual.Model D) : Measure Dual.Raw :=
  allTime.prod ((Dual.K L).prod (volume : Measure ℝ))

instance endlessSigma (L : Dual.Model D) : SigmaFinite (endless L) := by
  unfold endless
  infer_instance

theorem endless_past (L : Dual.Model D) (T : ℝ≥0) :
    (endless L).restrict (Source.past T) = Dual.fullIntensity L T := by
  have he : Source.past T = Iic T ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext p
    simp [Source.past]
  rw [he,endless,← Measure.prod_restrict,Measure.restrict_univ,allTime_past,Dual.fullIntensity]

theorem endless_zero (L : Dual.Model D) : endless L Source.zeroTime = 0 := by
  have hb : Source.zeroTime ⊆ Source.past 0 := fun _ h => le_of_eq h
  have h := Source.full_zero L 0
  rw [← endless_past,Measure.restrict_apply Source.zero_meas,inter_eq_self_of_subset_left hb] at h
  exact h

def window (T : ℝ≥0) (N : ℤ → Ω → Measure Dual.Raw) (i : ℤ) (ω : Ω) :=
  (N i ω).restrict (Source.past T)

/-- The overlapping observations agree for every record. -/
theorem window_window {s t : ℝ≥0} (hst : s ≤ t) (N : ℤ → Ω → Measure Dual.Raw) :
    window s (window t N) = window s N := by
  funext i ω
  exact Measure.restrict_restrict_of_subset (show Source.past s ⊆ Source.past t from
    fun _ h => le_trans h hst)

variable [m : MeasurableSpace Ω] {Q : Measure Ω} {Y : Ω → Source.Space D}
    {L : Dual.Model D}

theorem record_map (hy : MeasurePreserving Y Q (Source.law D (endless L)))
    {E : Type} [MeasurableSpace E] {g : Source.Space D → E} (hg : Measurable g) :
    Q.map (fun ω => g (Y ω)) = (Source.law D (endless L)).map g :=
  (Measure.map_map hg hy.measurable).symm.trans
    (congrArg (fun μ : Measure (Source.Space D) => μ.map g) hy.map_eq)

variable [IsProbabilityMeasure Q]

/-- All time windows have the required marked Poisson law, on one
sample space with exactly the same marks on their common past. -/
theorem window_axis (hy : MeasurePreserving Y Q (Source.law D (endless L))) (T : ℝ≥0) :
    Dual.AxisPRM Q L T (window T (Source.Lift.driver Y)) := by
  let δ := endless L
  let S := Source.past T
  have hs := Source.past_meas T
  have hm (i : ↥D) : Measurable (fun ω : Source.Space D => (Source.noise D i.val ω).restrict S) := by
    rw [Source.on_site i]
    exact (Source.slice_meas S hs).comp (measurable_pi_apply i)
  have eq (B : Set Dual.Raw) (mb : MeasurableSet B) : δ (B ∩ S) = Dual.fullIntensity L T B := by
    rw [← Measure.restrict_apply mb]
    exact congrArg (fun μ : Measure Dual.Raw => μ B) (endless_past L T)
  refine ⟨fun i => (hm i).comp hy.measurable,?_,?_,?_⟩
  · intro i B mb fb
    simp only [window,Source.Lift.driver,Measure.restrict_apply mb]
    rw [record_map hy (Source.eval_meas i (mb.inter hs)),
      Source.site_law i _ (mb.inter hs) (by rwa [eq B mb]),eq B mb]
  · intro i n B mb fb hd
    have hi := Source.pull_independent ((Source.project δ i).comp hy) (fun j => B j ∩ S)
      (fun j => (mb j).inter hs) (fun j => by rw [eq _ (mb j)]; exact fb j)
      (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left)
    have he (j : Fin n) (ω : Ω) :
        window T (Source.Lift.driver Y) i.val ω (B j) =
          Source.noise D i.val (Y ω) (B j ∩ S) := Measure.restrict_apply (mb j)
    simp_rw [he,Source.on_site i]
    exact hi
  · let f := fun i : ↥D => fun ω : Source.Space D => (Source.noise D i.val ω).restrict S
    have hind : iIndepFun f (Source.law D δ) := by
      have he : f = fun i ω => Source.slice S (ω i) := by
        funext i ω
        simp only [f,Source.on_site i,Source.slice]
      rw [he]
      exact iIndepFun_pi (μ := fun _ : ↥D => Source.cloudLaw δ)
        (X := fun _ => Source.slice S) (fun _ => (Source.slice_meas S hs).aemeasurable)
    have hv : Measurable (fun ω => fun i => f i ω) := measurable_pi_iff.mpr hm
    change iIndepFun (fun i ω => f i (Y ω)) Q
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hy.measurable).aemeasurable)).mpr
    have hf : ∀ i, AEMeasurable (f i) (Source.law D δ) := fun i => (hm i).aemeasurable
    refine (record_map hy hv).trans ((hind.map_fun_eq_pi_map hf).trans ?_)
    exact congrArg Measure.pi (funext fun i => (record_map hy (hm i)).symm)

end SHEUnified.R3

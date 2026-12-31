import Unified.Theory05.WalshCross
import SheTheorem.PredictableRead

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

def mask (A : NoiseSet) : Field Ω :=
  fun t _ x => A.carrier.indicator (1 : ℝ × ℝ → ℝ) (t,x)

theorem mask_pred (F : Filtration ℝ≥0 m) (A : NoiseSet) : PredictableField F (mask A) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1:ℝ)) := measurable_coe_nnreal_real.comp ((Picard.predictable_time (F := F)).comp
    (measurable_fst (β := ℝ)))
  exact ((measurable_const (a := (1:ℝ))).indicator A.measurable).comp (ht.prodMk measurable_snd)

theorem slab_eq (t : ℝ≥0) :
    slab t = volume.restrict (Ioc (0:ℝ) t ×ˢ (univ : Set ℝ)) := by
  rw [slab,Measure.restrict_prod_eq_prod_univ,Measure.volume_eq_prod]

omit m in
theorem read_mask (A : NoiseSet) (t : ℝ≥0) (ω : Ω) :
    readAt (mask A) ω =ᵐ[slab t] A.carrier.indicator (1 : ℝ × ℝ → ℝ) := by
  rw [slab_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  simp only [readAt,mask,Real.coe_toNNReal _ hz.1.1.le]

theorem mask_local (F : Filtration ℝ≥0 m) (P : Measure Ω) (A : NoiseSet) :
    LocallySquareIntegrable P (mask A) := by
  intro t
  apply ae_of_all
  intro ω
  rw [← read_two (mask_pred F A)]
  have hm : MemLp (A.carrier.indicator (1 : ℝ × ℝ → ℝ)) 2 volume :=
    memLp_indicator_const _ A.measurable.nullMeasurableSet 1 (Or.inr A.finiteVolume)
  exact (hm.mono_measure (show slab t ≤ volume by rw [slab_eq]; exact Measure.restrict_le_self)).ae_eq
    (read_mask A t ω).symm

theorem clock_zero (B : Fin d → NoiseSet) (i j : Fin d) : clock B i j 0 = 0 := by
  have h : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])
  have he : volume (untilSet (B i) 0 ∩ untilSet (B j) 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with z hz hmem
    exact hz (le_antisymm hmem.1.2 ((B i).nonnegTime z hmem.1.1))
  simp only [clock,Measure.real,he,ENNReal.toReal_zero]

omit m in
theorem cov_mask (B : Fin d → NoiseSet) (i j : Fin d) (t : ℝ≥0) (ω : Ω) :
    cov (mask (B i)) (mask (B j)) t ω = clock B i j t := by
  have he : cov (mask (B i)) (mask (B j)) t ω =
      (slab t).real ((B i).carrier ∩ (B j).carrier) := by
    rw [cov,← integral_indicator_one ((B i).measurable.inter (B j).measurable)]
    apply integral_congr_ae
    filter_upwards [read_mask (B i) t ω,read_mask (B j) t ω] with z hi hj
    rw [hi,hj]
    by_cases a : z ∈ (B i).carrier <;> by_cases b : z ∈ (B j).carrier <;> simp [indicator,a,b]
  have hc := clock_diff B i j (s := 0) (t := t) bot_le
  rw [clock_zero,sub_zero] at hc
  rw [he,slab_eq,measureReal_restrict_apply ((B i).measurable.inter (B j).measurable),hc]
  congr 1
  ext z
  simp [window]
  tauto

omit m in
theorem gram_mask (B : Fin d → NoiseSet) (c : Fin d → ℝ) (t : ℝ≥0) (ω : Ω) :
    gramPath (fun i => mask (B i)) c c t ω = quad (clock B) c t := by
  simp only [gramPath,quad,cov_mask]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

def observations (B : Fin d → NoiseSet) :=
  sample W (fun i => mask_pred F (B i)) (fun i => mask_local F P (B i))

theorem observations_adapted (B : Fin d → NoiseSet) (i : Fin d) :
    Adapted F (observations W B i) :=
  fun t => ((localIntegral_spec W (mask_pred F (B i)) (mask_local F P (B i))).2.2.1 t).measurable

theorem mask_square (law : Scalar W) (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    Locally (fun Y => Martingale Y F P) F
      (fun t ω => project (observations W B) c t ω ^ 2 - quad (clock B) c t) P := by
  have h := cross_local law (fun i => mask_pred F (B i)) (fun i => mask_local F P (B i)) c c
  unfold centered at h
  simp only [gram_mask] at h
  simp only [sq]
  exact h

#print axioms mask_square
end Theory05.Walsh

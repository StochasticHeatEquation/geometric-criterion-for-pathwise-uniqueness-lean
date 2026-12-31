import Unified.DotTakeover.LocalizedAncestor.Original
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
The ancestors constants and the large-grid threshold may be chosen
after the point (t,y). Countability selects one set of positive volume
where fixed constants work. No measurability of a choice of constants
or of the error terms is assumed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
open Unified.Local17.Physical (powerIndex)
set_option maxHeartbeats 1200000

variable {α γ : ℝ}

theorem read_enlarge (Y Z : State) {r r' s B B' : ℝ} (hr : r ≤ r') (hb : B ≤ B') (x : ℝ) :
    read Y Z r s B x ≤ read Y Z r' s B' x := by
  by_cases hw : x ∈ window Y s B
  · have hw' : x ∈ window Y s B' := le_trans (show HeatStart.evolve Y s x ≤ B from hw) hb
    rw [read,indicator_of_mem hw,read,indicator_of_mem hw']
    exact measureReal_mono (Metric.ball_subset_ball hr)
  rw [read,indicator_of_notMem hw]
  exact (read_range _ _ _ _ _ _).1

theorem mean_enlarge (A : Trial α γ) {r r' h B B' : ℝ}
    (hr : r ≤ r') (hb : B ≤ B') (p : ℝ × ℝ) :
    mean A.Q A.X A.Y h r h B p ≤ mean A.Q A.X A.Y h r' h B' p := by
  obtain ⟨V,W,mV,mW,eq⟩ := A.law.2
  rw [raw_version eq,raw_version eq]
  have mm : Measurable (fun ω : A.Ω => (ω,p.1-h)) := measurable_id.prodMk measurable_const
  let f (ω : A.Ω) := read (V (cut h p.1) ω) (W (cut h p.1) ω) r' h B' p.2
  have mf : Measurable f :=
    read_meas (mV.comp mm) (mW.comp mm) measurable_const r' h B'
  have hi : Integrable f A.Q := by
    refine Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    unfold f
    rw [Real.norm_of_nonneg (read_range _ _ _ _ _ _).1]
    exact (read_range _ _ _ _ _ _).2
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => (read_range _ _ _ _ _ _).1)
    hi (ae_of_all _ fun _ => read_enlarge _ _ hr hb _)

def atPoint (A : Trial α γ) (L C : ℝ) (N : ℕ) :=
  originalSum A.Q A.X A.Y L C (powerIndex α γ) N

theorem atPoint_meas (A : Trial α γ) (L C : ℝ) (N : ℕ) :
    Measurable (atPoint A L C N) := by
  unfold atPoint originalSum old
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact measurable_const.mul (mean_meas A.law.2 _ _ _ _)

theorem atPoint_enlarge (A : Trial α γ) {L L' C C' : ℝ}
    (hl : L ≤ L') (hc : C ≤ C') (N : ℕ) (p : ℝ × ℝ) :
    atPoint A L C N p ≤ atPoint A L' C' N p := by
  unfold atPoint originalSum old
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (mean_enlarge A
    (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (scale_pos i).le _)) p)
    (Real.rpow_nonneg (scale_pos i).le _)

theorem lower_set {b : ℝ} {f : ℕ → ℝ × ℝ → ℝ} (mf : ∀ n, Measurable (f n)) :
    MeasurableSet {p | Lower b (fun n => f n p)} := by
  have e : {p | Lower b (fun n => f n p)} =
      {p | Tendsto (fun n => max 0 (b - f n p)) atTop (𝓝 0)} := by
    ext p
    refine ⟨fun h => deficit_zero h,fun h => ?_⟩
    refine ⟨_,fun n => le_max_left _ _,h,Eventually.of_forall fun n => ?_⟩
    exact sub_le_comm.mp (le_max_right _ _)
  rw [e]
  exact measurableSet_tendsto (𝓝 0) (f:=fun n p => max 0 (b - f n p))
    (fun n => measurable_const.max (measurable_const.sub (mf n)))

/-- The weakest order of choices in ancestors.tex. -/
def PointwiseAncestors (S : ℕ → Trial α γ) : Prop :=
  ∀ t ∈ times, ∀ y : ℝ, |y| ≤ 1 →
    ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Lower (c*N) (fun n => atCenter (S n) L C₃ N t y)

def goodCenters (S : ℕ → Trial α γ) (j : ℕ × ℕ × ℕ) : Set (ℝ × ℝ) :=
  ⋂ N : ℕ, ⋂ (_ : j.2.2 ≤ N),
    {p | Lower ((1/((j.2.1:ℝ)+1))*N)
        (fun n => atPoint (S n) (j.1+1) (j.1+1) N p)}

theorem goodCenters_meas (S : ℕ → Trial α γ) (j : ℕ × ℕ × ℕ) :
    MeasurableSet (goodCenters S j) := by
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => ?_
  exact lower_set (fun n => atPoint_meas (S n) _ _ N)

theorem goodCenters_cover {S : ℕ → Trial α γ} (ha : PointwiseAncestors S) :
    ∀ᵐ p ∂domain 1, p ∈ ⋃ j, goodCenters S j := by
  filter_upwards [in_domain] with p hp
  obtain ⟨L,B,c,_,_,hc,h⟩ := ha p.1 hp.1 p.2 hp.2
  obtain ⟨J,hJ⟩ := exists_nat_gt (max L B)
  obtain ⟨K,hK⟩ := exists_nat_one_div_lt hc
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine mem_iUnion.mpr ⟨(J,K,M),mem_iInter.mpr fun N => mem_iInter.mpr fun hN => ?_⟩
  obtain ⟨e,nn,lim,low⟩ := hM N hN
  refine ⟨e,nn,lim,?_⟩
  filter_upwards [low] with n hn
  have leL : L ≤ (J:ℝ)+1 := by linarith [le_max_left L B]
  have leB : B ≤ (J:ℝ)+1 := by linarith [le_max_right L B]
  have h' := atPoint_enlarge (S n) leL leB N p
  have eq : atCenter (S n) L B N p.1 p.2 = atPoint (S n) L B N p :=
    (center_eq (S n) L B N p.1 p.2).symm
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg N)) (le_refl (e n))).trans
    (hn.trans (eq.le.trans h'))

theorem select_centers {S : ℕ → Trial α γ} (ha : PointwiseAncestors S) :
    ∃ j, 0 < (domain 1).real (goodCenters S j) := by
  by_contra! h
  have hzero : (domain 1) (⋃ j, goodCenters S j) = 0 := by
    refine measure_iUnion_null fun j => ?_
    by_contra hne
    exact (not_lt.mpr (h j)) (ENNReal.toReal_pos hne (measure_ne_top _ _))
  have a : ∀ᵐ p ∂domain 1, p ∉ ⋃ j, goodCenters S j := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hzero
  have hbad : ∀ᵐ _p ∂domain 1, False :=
    (a.and (goodCenters_cover ha)).mono fun _ hp => hp.1 hp.2
  have hz : (domain 1) univ = 0 := by simpa [ae_iff] using hbad
  have e := domain_volume
  rw [measureReal_def,hz,ENNReal.toReal_zero] at e
  norm_num at e

end Unified.DotTakeover.LocalizedAncestor

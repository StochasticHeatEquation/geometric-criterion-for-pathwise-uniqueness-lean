import DotBias6.ActualLow
import Unified.BridgeLimitPath

/-! Moving intervals include both endpoints, including a possible jump
at the right endpoint. Convert the extended integral into a finite
ordinary integral on the original translation interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

def probe (a b : ℝ≥0) (i : ℕ) := min b (max a (denseSeq ℝ≥0 i))

theorem probe_mem {a b : ℝ≥0} (hab : a ≤ b) (i : ℕ) :
    probe a b i ∈ Icc a b :=
  ⟨le_min hab (le_max_left ..),min_le_left ..⟩

theorem probe_above {a b t : ℝ≥0} {u : ℝ≥0 → ℝ} {d : ℝ}
    (hu : IsRightContinuous u) (ht : t ∈ Icc a b) (hd : d < u t) :
    ∃ i, d < u (probe a b i) := by
  rcases ht.2.eq_or_lt with e|e
  · obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := (denseRange_denseSeq ℝ≥0).exists_between
      (show b < b+1 from lt_add_of_pos_right _ zero_lt_one)
    exact ⟨i,by rw [probe,min_eq_left (hi.le.trans (le_max_right ..)),← e]; exact hd⟩
  obtain ⟨i,hi,hb,h⟩ := dense_above hu e hd
  exact ⟨i,by rw [probe,max_eq_right (ht.1.trans hi.le),min_eq_right hb.le]; exact h⟩

theorem probe_osc {a b : ℝ≥0} (hab : a ≤ b) {u : ℝ≥0 → ℝ}
    (hu : IsRightContinuous u) (d : ℝ) :
    (∃ s ∈ Icc a b, ∃ t ∈ Icc a b, d < |u s - u t|) ↔
      ∃ i j : ℕ, d < |u (probe a b i) - u (probe a b j)| := by
  constructor
  · rintro ⟨s,hs,t,ht,h⟩
    obtain ⟨i,hi⟩ := probe_above (u := fun r => |u r - u t|)
      (fun r => ((hu r).sub continuousWithinAt_const).abs) hs h
    obtain ⟨j,hj⟩ := probe_above (u := fun r => |u (probe a b i) - u r|)
      (fun r => (continuousWithinAt_const.sub (hu r)).abs) ht hi
    exact ⟨i,j,hj⟩
  · rintro ⟨i,j,h⟩
    exact ⟨_,probe_mem hab i,_,probe_mem hab j,h⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω}
  {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {c v : ℝ} {T : ℝ≥0}

theorem probe_meas [IsProbabilityMeasure Q] {U : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (U t))
    (hc : ∀ ω, IsRightContinuous (fun t => U t ω))
    {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b) (d : ℝ) :
    Measurable (fun t => Q {ω | ∃ i j : ℕ,
      d < |U (probe (a t) (b t) i) ω - U (probe (a t) (b t) j) ω|}) := by
  let V := fun (i : ℕ) (p : ℝ × Ω) => U (probe (a p.1) (b p.1) i) p.2
  have hj := Unified.BridgeLimit.joint_of_right hm hc
  have h (i : ℕ) : Measurable (V i) :=
    hj.comp (((hb.comp measurable_fst).min
      ((ha.comp measurable_fst).max measurable_const)).prodMk measurable_snd)
  let B := {p : ℝ × Ω | ∃ i j : ℕ, d < |V i p - V j p|}
  have hB : MeasurableSet B := by
    simp only [B,setOf_exists]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((h i).sub (h j)))
  exact measurable_measure_prodMk_left (ν := Q) hB

def realOsc (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (c v : ℝ) (t : ℝ) :=
  Q.real (osc Z (t+c).toNNReal (t+c+v).toNNReal (log 2))

theorem ordinary_osc [IsProbabilityMeasure P] (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hv : 0 ≤ v)
    (hcT : ∀ t ∈ Icc (5/4:ℝ) (3/2), t+c+v ≤ (T:ℝ)) :
    let Q := law P Z T
    IntegrableOn (realOsc Q Z c v) (Ioc (5/4:ℝ) (3/2)) volume ∧
    ENNReal.ofReal (∫ t in Ioc (5/4:ℝ) (3/2), realOsc Q Z c v t) = oscAverage Q Z c v := by
  classical
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let L := fun t ω => log (Z (min T t) ω)
  have hr : ∀ᵐ ω ∂Q, IsRightContinuous (fun t => L t ω) := by
    filter_upwards [hc.filter_mono hac.ae_le,positive hm hn hc h0 T] with ω hw hp
    obtain ⟨b,hb,hb'⟩ := hp
    intro t
    exact ((Unified.Tail.cadlag_min hw T).isRightContinuous t).log
      (hb.trans_le (hb' _ (min_le_left T t)).1).ne'
  obtain ⟨B,hs,hb,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  let U := fun t ω => if ω ∈ B then 0 else L t ω
  have hu (t) : Measurable (U t) := Measurable.ite hb measurable_const
    (((hm.1 _).measurable.mono (F.le _) le_rfl).log)
  have ht (ω) : IsRightContinuous (fun t => U t ω) := by
    by_cases h : ω ∈ B
    · simp only [U,if_pos h]
      exact fun _ => tendsto_const_nhds
    · simp only [U,if_neg h]
      exact Classical.byContradiction fun h' => h (hs h')
  let a := fun t : ℝ => (t+c).toNNReal
  let b := fun t : ℝ => (t+c+v).toNNReal
  have ha : Measurable a := measurable_real_toNNReal.comp (measurable_id.add measurable_const)
  have hb' : Measurable b :=
    measurable_real_toNNReal.comp ((measurable_id.add measurable_const).add measurable_const)
  let G := fun t => Q {ω | ∃ i j : ℕ,
    log 2 < |U (probe (a t) (b t) i) ω - U (probe (a t) (b t) j) ω|}
  have hg : Measurable G := probe_meas hu ht ha hb' (log 2)
  let S := Ioc (5/4:ℝ) (3/2)
  have he : realOsc Q Z c v =ᵐ[volume.restrict S] fun t => (G t).toReal := by
    filter_upwards [ae_restrict_mem (s := S) measurableSet_Ioc] with t h
    have hab : a t ≤ b t := Real.toNNReal_mono (le_add_of_nonneg_right hv)
    have hbt : b t ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hcT t (Ioc_subset_Icc_self h))
    apply congrArg ENNReal.toReal
    apply measure_congr
    apply eventuallyEqSet_iff.mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hw
    have he' (s : ℝ≥0) (hs' : s ∈ Icc (a t) (b t)) : U s ω = log (Z s ω) := by
      simp [U,hw,L,min_eq_right (hs'.2.trans hbt)]
    refine Iff.trans ?_ (probe_osc hab (ht ω) (log 2))
    constructor
    · rintro ⟨s,hs',r,hr',h'⟩
      exact ⟨s,hs',r,hr',by rw [he' s hs',he' r hr']; exact h'⟩
    · rintro ⟨s,hs',r,hr',h'⟩
      exact ⟨s,hs',r,hr',by rwa [he' s hs',he' r hr'] at h'⟩
  have hi : Integrable (realOsc Q Z c v) (volume.restrict S) := by
    have hms := hg.ennreal_toReal.aestronglyMeasurable.congr he.symm
    refine (integrable_const (1:ℝ)).mono' hms (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ realOsc Q Z c v t from measureReal_nonneg)]
    exact measureReal_le_one
  refine ⟨hi,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => measureReal_nonneg)]
  exact lintegral_congr fun _ => ofReal_measureReal (measure_ne_top Q _)

#check @ordinary_osc
#print axioms ordinary_osc
end DotBias6

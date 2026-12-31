import Unified.TailHit
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open ENNReal
variable {X A : ℝ≥0 → Ω → ℝ≥0∞} {ω : Ω} {t : ℝ≥0} {b : ℝ≥0∞}

def ClockCap (A : ℝ≥0 → Ω → ℝ≥0∞) :=
  ∀ t b ω, A (hit A t b ω) ω ≤ b

omit m in
theorem clock_cap_of_integral (g : Ω → ℝ → ℝ≥0∞) :
    ClockCap (fun t ω => ∫⁻ s in Ioc (0:ℝ) t, g ω s) := by
  intro t b ω
  let A := fun t : ℝ≥0 => fun ω => ∫⁻ s in Ioc (0:ℝ) t, g ω s
  let u := hit A t b ω
  let q := denseSeq ℝ≥0
  let J := {i : ℕ // q i < u}
  let S (i : J) := Ioc (0:ℝ) (q i.val : ℝ)
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total (q i.val) (q j.val) with h|h
    · exact ⟨j,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h)⟩
  have he : Ioo (0:ℝ) u = ⋃ i, S i := by
    ext s
    rw [mem_iUnion]
    constructor
    · rintro ⟨hs,hu⟩
      have h : s.toNNReal < u := by rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.le]; exact hu
      have hh : Dense (range q) := denseRange_denseSeq _
      obtain ⟨_,⟨i,rfl⟩,hi,hj⟩ := hh.exists_between h
      exact ⟨⟨i,hj⟩,hs,Real.toNNReal_le_iff_le_coe.mp hi.le⟩
    · rintro ⟨i,hi,hj⟩
      exact ⟨hi,hj.trans_lt (NNReal.coe_lt_coe.mpr i.property)⟩
  change (∫⁻ s in Ioc (0:ℝ) u, g ω s) ≤ b
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,he,setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun i => before_hit (X:=A) (ω:=ω) (t:=t) (b:=b) _ i.property

def size (M : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) := ‖M s ω‖ₑ

def SquareBound (P : Measure Ω) (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → E)
    (A : ℝ≥0 → Ω → ℝ≥0∞) :=
  ∀ {U V : Ω → ℝ≥0}, IsStoppingTime F (fun ω => (U ω : WithTop ℝ≥0)) →
    IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)) → U ≤ V → ∀ t : ℝ≥0,
    (∀ ω, V ω ≤ t) →
    (∫⁻ ω, ‖M (V ω) ω - M (U ω) ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, (A (V ω) ω - A (U ω) ω) ∂P

variable {M : ℝ≥0 → Ω → E}

omit m in
theorem good_event (hc : Continuous (fun s => M s ω)) (hz : M 0 ω = 0)
    (hm : Monotone (fun s => A s ω)) (l d : ℝ≥0∞)
    (hp : 2*l < peak (size M) t ω) (ha : A t ω ≤ d) :
    let U := hit (size M) t l ω
    let V := max U (min (hit (size M) t (2*l) ω) (hit A t d ω))
    l ≤ ‖M V ω - M U ω‖ₑ := by
  have hh : hit A t d ω = t := by
    refine le_antisymm (hit_le ..) (le_of_not_gt fun h => ?_)
    obtain ⟨u,hu,hb⟩ := (hit_lt le_rfl).mp h
    exact hb.not_ge ((hm hu.le).trans ha)
  have hle : hit (size M) t l ω ≤ hit (size M) t (2*l) ω := by
    apply le_of_not_gt
    intro he
    obtain ⟨u,hu,hb⟩ := (hit_lt (hit_le ..)).mp he
    exact hb.not_ge ((before_hit u hu).trans (by rw [two_mul]; exact le_self_add))
  dsimp only
  rw [hh,min_eq_left (hit_le ..),max_eq_right hle]
  have h1 := hit_val_le (X := size M) (t := t) (b := l) (ω := ω) hc.eNorm (by simp [size,hz])
  have h2 := le_hit_val (X := size M) (ω := ω) hc.eNorm hp
  by_contra! h
  have hx := ENNReal.add_lt_add_of_lt_of_le (show size M (hit (size M) t l ω) ω ≠ ∞ from eNorm_ne_top) h h1
  rw [← two_mul] at hx
  exact hx.not_ge (h2.trans (by
    unfold size at *
    exact (congrArg (fun x : E => ‖x‖ₑ) (sub_add_cancel _ _)).symm.le.trans (eNorm_add_le _ _)))


variable [F.IsRightContinuous]

theorem large_small (hs : SquareBound P F M A)
    (hc : ∀ ω, Continuous (fun s => M s ω)) (hz : M 0 = 0)
    (hx : Adapted F (size M)) (ha : Adapted F A)
    (hm : ∀ ω, Monotone (fun s => A s ω)) (hcap : ClockCap A)
    (t : ℝ≥0) (l d : ℝ≥0∞) :
    l^2 * P {ω | 2*l < peak (size M) t ω ∧ A t ω ≤ d} ≤
      2 * (d * P {ω | l ≤ peak (size M) t ω}) := by
  let U := hit (size M) t l
  let W := hit (size M) t (2*l)
  let C := hit A t d
  let V := fun ω => max (U ω) (min (W ω) (C ω))
  have hd : Detect (size M) := detect_cont fun ω => (hc ω).eNorm
  have hu := hit_stop hx hd t l
  have hv : IsStoppingTime F (fun ω => (V ω : WithTop ℝ≥0)) := by
    simp only [V,WithTop.coe_max,WithTop.coe_min]
    exact hu.max ((hit_stop hx hd t _).min (hit_stop ha (detect_mono hm) t _))
  have hp := peak_meas hx hd t
  have hb := hs (U := U) (V := V) hu hv (fun ω => le_max_left ..) t
    (fun ω => max_le (hit_le ..) (min_le_of_left_le (hit_le ..)))
  refine le_trans ?_ (hb.trans (mul_le_mul_right ?_ _))
  · let S := {ω | 2*l < peak (size M) t ω ∧ A t ω ≤ d}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hp).inter
      (measurableSet_le ((ha t).mono (F.le t) le_rfl) measurable_const)
    rw [← setLIntegral_const,← lintegral_indicator hS]
    apply lintegral_mono
    intro ω
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      exact pow_le_pow_left₀ bot_le (good_event (hc ω) (congrFun hz ω) (hm ω) l d hw.1 hw.2) _
    rw [indicator_of_notMem hw]
    exact bot_le
  · rw [← setLIntegral_const,← lintegral_indicator (measurableSet_le measurable_const hp)]
    apply lintegral_mono
    intro ω
    by_cases hvu : V ω ≤ U ω
    · exact (tsub_eq_zero_of_le (hm ω hvu)).le.trans bot_le
    have hw : U ω < min (W ω) (C ω) := lt_of_not_ge fun h =>
      hvu (max_le le_rfl h)
    have hlt : hit (size M) t l ω < t := hw.trans_le ((min_le_left ..).trans (hit_le ..))
    obtain ⟨s,hs',hl⟩ := (hit_lt le_rfl).mp hlt
    have hl' : l ≤ peak (size M) t ω := hl.le.trans (le_iSup₂_of_le s hs'.le le_rfl)
    rw [indicator_of_mem hl']
    exact tsub_le_self.trans ((hm ω (max_le (hw.le.trans (min_le_right ..))
      (min_le_right ..))).trans (hcap t d ω))

end Unified.Tail

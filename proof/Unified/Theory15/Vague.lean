import Unified.Theory15.Boxes

/-! A single continuous tent reads the positive-mass event from the
approximants and also gives the inner compact inequality. The limit
need not be given as a measurable map to the space of measures. -/
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15

def tent (l r s x : ℝ) : ℝ≥0 :=
  (min 1 (min ((x-l)/s) ((r-x)/s))).toNNReal

theorem tent_cont (l r s : ℝ) : Continuous (tent l r s) := by
  unfold tent
  fun_prop

theorem tent_support (l r : ℝ) {s : ℝ} (ps : 0 < s) :
    Function.support (fun x => (tent l r s x : ℝ≥0∞)) = Ioo l r := by
  ext x
  rw [Function.mem_support, ← pos_iff_ne_zero, ENNReal.coe_pos, tent,
    Real.toNNReal_pos, lt_min_iff, lt_min_iff, div_pos_iff_of_pos_right ps,
    div_pos_iff_of_pos_right ps, sub_pos, sub_pos, mem_Ioo]
  simp

theorem tent_off (l r : ℝ) {s : ℝ} (ps : 0 < s) (x : ℝ) (h : x ∉ Icc l r) :
    tent l r s x = 0 := by
  have no : x ∉ Function.support (fun u => (tent l r s u : ℝ≥0∞)) := by
    rw [tent_support l r ps]
    exact fun hx => h (Ioo_subset_Icc_self hx)
  simpa [Function.mem_support] using no

/-- Same test class as CriticalGeometry.vagueOn. -/
def CompactLimit (ν : ℕ → Measure ℝ) (B : Measure ℝ) : Prop :=
  ∀ (f : ℝ → ℝ≥0), Continuous f → ∀ l r : ℝ, (∀ x ∉ Icc l r, f x = 0) →
    Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂ν n) atTop (𝓝 (∫⁻ x, (f x : ℝ≥0∞) ∂B))

theorem compact_lower {ν : ℕ → Measure ℝ} {B : Measure ℝ} (lim : CompactLimit ν B)
    {l p q r : ℝ} (lp : l < p) (qr : q < r) :
    B (Ioo p q) ≤ liminf (fun n => ν n (Icc l r)) atTop := by
  let s := min (p-l) (r-q)
  have ps : 0 < s := lt_min (sub_pos.mpr lp) (sub_pos.mpr qr)
  have limt := lim _ (tent_cont l r s) l r (tent_off l r ps)
  have lo : B (Ioo p q) ≤ ∫⁻ x, (tent l r s x : ℝ≥0∞) ∂B := by
    rw [← lintegral_indicator_one measurableSet_Ioo]
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ Ioo p q
    · have left : s ≤ x-l := (min_le_left _ _).trans (by linarith [h.1])
      have right : s ≤ r-x := (min_le_right _ _).trans (by linarith [h.2])
      rw [indicator_of_mem h,tent,min_eq_left (le_min ((one_le_div ps).mpr left)
        ((one_le_div ps).mpr right))]
      simp
    · rw [indicator_of_notMem h]
      exact bot_le
  refine lo.trans (limt.liminf_eq.symm.le.trans (liminf_le_liminf ?_))
  filter_upwards with n
  rw [← lintegral_indicator_one measurableSet_Icc]
  refine lintegral_mono fun x => ?_
  by_cases h : x ∈ Icc l r
  · rw [indicator_of_mem h]
    change (tent l r s x : ℝ≥0∞) ≤ 1
    exact_mod_cast (show tent l r s x ≤ 1 from by simp [tent,Real.toNNReal_le_iff_le_coe])
  · simp [h,tent_off l r ps x h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {T b : ℝ} {B : Ω → Measure ℝ}
  {D : ℕ → Ω → ℝ → ℝ≥0∞}

def approx (D : ℕ → Ω → ℝ → ℝ≥0∞) (w : Ω) (n : ℕ) : Measure ℝ :=
  volume.withDensity (D n w)

/-- Moving to any geometric subsequence does not lose the half-scale past. -/
theorem past_le (F : Filtration ℝ≥0 m) (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    {h : ℝ} (ph : 0 < h) :
    F (T-h).toNNReal ≤ ⨆ j, cuts F ht hb sb j := by
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le sb).const_mul T
  rw [mul_zero] at z
  obtain ⟨j,hj⟩ := (z.eventually (gt_mem_nhds ph)).exists
  exact le_iSup_of_le j (F.mono (Real.toNNReal_mono
    (sub_le_sub_left (show T*b^j < h from hj).le T)))

def HalfAdapted (F : Filtration ℝ≥0 m) (T : ℝ) (D : ℕ → Ω → ℝ → ℝ≥0∞) : Prop :=
  ∀ n : ℕ, Measurable[(F (T-T*(1/2:ℝ)^n).toNNReal).prod (borel ℝ)]
    (fun z : Ω × ℝ => D n z.1 z.2)

theorem HalfAdapted.ambient (ad : HalfAdapted F T D) (n : ℕ) :
    Measurable (fun z : Ω × ℝ => D n z.1 z.2) :=
  (ad n).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl

theorem inner
    (lim : ∀ᵐ w ∂P, CompactLimit (approx D w) (B w)) (l p q r : ℝ)
    (lp : l < p) (_pq : p < q) (qr : q < r) :
    ∀ᵐ w ∂P, B w (Ioo p q) ≤ liminf (fun n => ∫⁻ x in Icc l r, D n w x) atTop := by
  filter_upwards [lim] with w hw
  simpa only [approx,withDensity_apply _ measurableSet_Icc] using compact_lower hw lp qr

theorem read_prod {α : Type*} [MeasurableSpace α] {d : α → ℝ → ℝ≥0∞}
    {f : ℝ → ℝ≥0∞} (md : Measurable (fun z : α × ℝ => d z.1 z.2))
    (mf : Measurable f) : Measurable (fun w => ∫⁻ x, d w x * f x) :=
  (md.mul (mf.comp measurable_snd)).lintegral_prod_right'

theorem HalfAdapted.positive_pre (ad : HalfAdapted F T D)
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (lim : ∀ᵐ w ∂P, CompactLimit (approx D w) (B w)) (l r : ℝ) :
    AEStronglyMeasurable[⨆ j, cuts F ht hb sb j]
      (flag {w | 0 < B w (Ioo l r)}) P := by
  let f := fun x => (tent l r 1 x : ℝ≥0∞)
  let Y := fun n w => ∫⁻ x, f x ∂approx D w n
  have mf : Measurable f := (tent_cont l r 1).measurable.coe_nnreal_ennreal
  have my (n : ℕ) : Measurable[⨆ j, cuts F ht hb sb j] (Y n) := by
    have eq : Y n = fun w => ∫⁻ x, D n w x * f x := by
      funext w
      exact lintegral_withDensity_eq_lintegral_mul volume
        ((ad.ambient n).comp (measurable_const.prodMk measurable_id)) mf
    rw [eq]
    exact @read_prod Ω (⨆ j, cuts F ht hb sb j) (D n) f
      ((ad n).mono (MeasurableSpace.prod_mono
        (past_le F ht hb sb (h := T*(1/2:ℝ)^n) (by positivity)) le_rfl) le_rfl) mf
  have mY : Measurable[⨆ j, cuts F ht hb sb j] (fun w => liminf (fun n => Y n w) atTop) :=
    Measurable.liminf my
  let A := {w | 0 < liminf (fun n => Y n w) atTop}
  have ma : MeasurableSet[⨆ j, cuts F ht hb sb j] A :=
    measurableSet_lt measurable_const mY
  have sm : StronglyMeasurable[⨆ j, cuts F ht hb sb j] (flag A) :=
    stronglyMeasurable_const.indicator ma
  refine sm.aestronglyMeasurable.congr ?_
  filter_upwards [lim] with w hw
  have eq : (liminf (fun n => Y n w) atTop) = ∫⁻ x, f x ∂B w :=
    (hw _ (tent_cont l r 1) l r (tent_off l r zero_lt_one)).liminf_eq
  have iff : w ∈ A ↔ 0 < B w (Ioo l r) := by
    change 0 < liminf (fun n => Y n w) atTop ↔ _
    rw [eq,lintegral_pos_iff_support mf,show Function.support f = Ioo l r from
      tent_support l r zero_lt_one]
  by_cases h : w ∈ A
  · simp [flag,h,iff.mp h]
  · simp [flag,h,mt iff.mpr h]

end Unified.Theory15

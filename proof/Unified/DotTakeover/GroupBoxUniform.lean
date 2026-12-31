import Actual.Family

/- The compact-containment argument of Actual.Family, with the index
   generalized from a sequence to an arbitrary set of realizations.
   In particular one compact set can be chosen for all solutions. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

variable {J : Type*} {Ωn : J → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    {E U : Type*} {Z : ∀ n, Ωn n → E}

def TightAll [TopologicalSpace E] (Pn : ∀ n, Measure (Ωn n)) (Z : ∀ n, Ωn n → E) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, Pn n {ω | Z n ω ∉ K} ≤ ε

theorem TightAll.image [TopologicalSpace E] [TopologicalSpace U] (h : TightAll Pn Z)
    {f : E → U} (hf : Continuous f) : TightAll Pn (fun n ω => f (Z n ω)) := by
  intro ε hε
  obtain ⟨K,hK,hm⟩ := h ε hε
  refine ⟨_,hK.image hf,fun n => le_trans (measure_mono ?_) (hm n)⟩
  exact fun _ hw hz => hw (mem_image_of_mem f hz)

theorem TightAll.pair [TopologicalSpace E] [TopologicalSpace U] (h : TightAll Pn Z)
    {Y : ∀ n, Ωn n → U} (hY : TightAll Pn Y) : TightAll Pn (fun n ω => (Z n ω,Y n ω)) := by
  intro ε hε
  obtain ⟨K,hK,hm⟩ := h (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨L,hL,hn⟩ := hY (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
  refine ⟨_,hK.prod hL,fun n => le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add (hm n) (hn n)).trans_eq (ENNReal.add_halves ε)))⟩
  intro ω hw
  by_cases hz : Z n ω ∈ K
  · exact Or.inr (fun hy => hw ⟨hz,hy⟩)
  exact Or.inl hz

theorem all_countable {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {X : ∀ n, Ωn n → ∀ i, E i} (h : ∀ i, TightAll Pn (fun n ω => X n ω i)) :
    TightAll Pn X := by
  intro ε hε
  obtain ⟨u,hu,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose K hK hm using fun i => h i (u i) (hu i)
  refine ⟨Set.pi univ K,isCompact_univ_pi hK,fun n => ?_⟩
  refine le_trans (measure_mono (t:=⋃ i, {ω | X n ω i ∉ K i}) ?_)
    ((measure_iUnion_le _).trans ((tsum_le_tsum (fun i => hm i n)).trans hs.le))
  intro ω hw
  by_contra hh
  exact hw fun i _ => not_not.mp fun hi => hh (mem_iUnion.mpr ⟨i,hi⟩)

theorem all_moment [NormedAddCommGroup E] [ProperSpace E]
    {B : ℝ≥0∞} (hb : B ≠ ∞) (hm : ∀ n, AEMeasurable (fun ω => ‖Z n ω‖ₑ) (Pn n))
    (hi : ∀ n, (∫⁻ ω, ‖Z n ω‖ₑ ∂Pn n) ≤ B) : TightAll Pn Z := by
  intro ε hε
  let d := min ε 1
  have hd : 0 < d := lt_min hε zero_lt_one
  have hd' : d ≠ ∞ := (lt_of_le_of_lt (min_le_right ..) ENNReal.one_lt_top).ne
  obtain ⟨r,hr⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hb hd.ne')
  have hr' := zero_le.trans_lt hr
  refine ⟨_,isCompact_closedBall 0 (r:ℝ),fun n => ?_⟩
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div (hm n) hr'.ne'
    (ENNReal.natCast_ne_top _)).trans ((ENNReal.div_le_iff hr'.ne' (ENNReal.natCast_ne_top _)).mpr ?_))
  · intro ω hw
    simp only [mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,not_le] at hw
    change (r:ℝ≥0∞) ≤ ‖Z n ω‖ₑ
    simpa only [ofReal_norm,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hw.le
  · exact (hi n).trans (((ENNReal.div_le_iff' hd.ne' hd').mp hr.le).trans
      (mul_le_mul_left (min_le_left ..) _))

theorem all_approx [MetricSpace E] [CompleteSpace E]
    (h : ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ Y : ∀ n, Ωn n → E, TightAll Pn Y ∧ ∀ n,
        Pn n {ω | r < dist (Z n ω) (Y n ω)} ≤ ε) : TightAll Pn Z := by
  intro ε hε
  obtain ⟨u,hu,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ≥0)
  have hr0 (i) : 0 < (r i : ℝ) := NNReal.coe_pos.mpr (hr i)
  have hcover (i : ℕ) : ∃ K : Set E, IsCompact K ∧ ∀ n,
      Pn n {ω | Z n ω ∉ Metric.cthickening (r i) K} ≤ u i := by
    have hp := hu i
    obtain ⟨Y,hy,hd⟩ := h _ (hr0 i) (u i/2) (ENNReal.div_pos hp.ne' (by norm_num))
    obtain ⟨K,hK,hk⟩ := hy (u i/2) (ENNReal.div_pos hp.ne' (by norm_num))
    refine ⟨K,hK,fun n => le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      ((add_le_add (hd n) (hk n)).trans_eq (ENNReal.add_halves _)))⟩
    intro ω hw
    by_cases ht : (r i:ℝ) < dist (Z n ω) (Y n ω)
    · exact Or.inl ht
    exact Or.inr fun hy => hw (Metric.mem_cthickening_of_dist_le _ _ _ _ hy (not_lt.mp ht))
  choose K hK hm using hcover
  refine ⟨⋂ i, Metric.cthickening (r i) (K i),
    TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter fun _ => Metric.isClosed_cthickening),?_⟩
  · refine Metric.totallyBounded_iff.mpr fun d hd => ?_
    obtain ⟨i,hi⟩ := ((NNReal.continuous_coe.tendsto _ |>.comp hr').eventually_lt_const
      (show ((0:ℝ≥0):ℝ) < d/2 from half_pos hd)).exists
    obtain ⟨s,_,hf,hs'⟩ := (hK i).finite_cover_balls (half_pos hd)
    refine ⟨s,hf,?_⟩
    intro x hx
    obtain ⟨y,hy,hy'⟩ := Metric.mem_thickening_iff.mp
      (Metric.cthickening_subset_thickening (δ₁:=r i) hi _ (mem_iInter.mp hx i))
    obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hs' hy)
    exact mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball.mpr ((dist_triangle x y z).trans_lt
      ((add_lt_add hy' (Metric.mem_ball.mp hz')).trans_eq (add_halves d)))⟩
  · intro n
    refine le_trans (measure_mono (t:=⋃ i, {ω | Z n ω ∉ Metric.cthickening (r i) (K i)}) ?_)
      ((measure_iUnion_le _).trans ((tsum_le_tsum fun i => hm i n).trans hs.le))
    intro ω hw
    simpa only [mem_ofPred_eq,mem_iInter,mem_iUnion,not_forall] using hw


end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.all_approx
#print axioms SHEClosed.Actual.BoxTight.all_countable

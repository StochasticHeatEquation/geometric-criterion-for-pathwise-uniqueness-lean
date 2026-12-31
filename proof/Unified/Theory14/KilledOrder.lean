import Unified.Theory14.KilledPower

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed

variable {D : Finset ℤ} {L : Model D} {b : ℝ → ℝ} {s t r : ℝ} {x y : ℝ → Grid D}

theorem max_field (L : Model D) (hb : Monotone b) {a c : Grid D} (i : ↥D)
    (hi : c i ≤ a i) (hm : ∀ j, a j - c j ≤ a i - c i) :
    field L b a i ≤ field L b c i := by
  have hn (k : ℤ) : outside a k - outside c k ≤ a i - c i := by
    unfold outside
    split
    · exact hm _
    · simpa using sub_nonneg.mpr hi
  unfold field lap
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hn (i.val - 1),hn (i.val + 1)]
  exact mul_le_mul_of_nonneg_left (hb hi)
    (mul_nonneg (first_nonneg L) (indicator_nonneg L i))

theorem segment.cont (hx : segment L b s t x) : ContinuousOn x (Icc s t) :=
  continuousOn_pi.mpr fun i u hu => (hx u hu i).continuousWithinAt

theorem segment.restrict (hx : segment L b s t x) {v w : ℝ} (hv : s ≤ v) (hw : w ≤ t) :
    segment L b v w x :=
  fun u hu i => (hx u (Icc_subset_Icc hv hw hu) i).mono (Icc_subset_Icc hv hw)

/-- The initial error is never amplified, uniformly in the mass cutoff. -/
theorem segment.bound (hx : segment L b s t x) (hy : segment L b s t y)
    (hb : Monotone b) {a : ℝ} (ha : 0 ≤ a) (hi : ∀ i, x s i - y s i ≤ a)
    (hr : r ∈ Icc s t) (j : ↥D) : x r j - y r j ≤ a := by
  let e := D.orderIsoOfFin rfl
  have h : ∀ i, x r (e i) - y r (e i) - a ≤ 0 := by
    apply maximum_principle (s := s) (t := t) (fun i v => x v (e i) - y v (e i) - a)
      _ (fun i => sub_nonpos.mpr (hi _)) _ r hr
    · exact fun i v hv => (((hx v hv (e i)).sub (hy v hv (e i))).sub_const a).continuousWithinAt
    · intro v hv i hp hm
      have hv' := Ioo_subset_Icc_self hv
      have dx := (hx v hv' (e i)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
      have dy := (hy v hv' (e i)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
      refine ⟨_,(dx.sub dy).sub_const a,sub_nonpos.mpr
        (max_field L hb (e i) (sub_nonneg.mp (ha.trans (sub_pos.mp hp).le)) ?_)⟩
      intro k
      obtain ⟨m,rfl⟩ := e.surjective k
      exact (sub_le_sub_iff_right _).mp (hm m)
  obtain ⟨i,rfl⟩ := e.surjective j
  exact sub_nonpos.mp (h i)

theorem segment.order (hx : segment L b s t x) (hy : segment L b s t y)
    (hb : Monotone b) (hi : x s ≤ y s) (hr : r ∈ Icc s t) : x r ≤ y r :=
  fun i => sub_nonpos.mp (hx.bound hy hb le_rfl (fun j => sub_nonpos.mpr (hi j)) hr i)

theorem segment.unique (hx : segment L b s t x) (hy : segment L b s t y)
    (hb : Monotone b) (hi : x s = y s) : EqOn x y (Icc s t) :=
  fun _ hr => le_antisymm (hx.order hy hb hi.le hr) (hy.order hx hb hi.ge hr)

theorem segment.contraction (hx : segment L b s t x) (hy : segment L b s t y)
    (hb : Monotone b) (hr : r ∈ Icc s t) : dist (x r) (y r) ≤ dist (x s) (y s) := by
  have h (i : ↥D) : |x s i - y s i| ≤ dist (x s) (y s) := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  have hlo := hy.bound hx hb (a := dist (x s) (y s)) dist_nonneg (fun j => by linarith [(abs_le.mp (h j)).1]) hr i
  exact ⟨by linarith,hx.bound hy hb dist_nonneg (fun j => (abs_le.mp (h j)).2) hr i⟩

theorem zero_segment (L : Model D) (hz : b 0 = 0) (s t : ℝ) :
    segment L b s t (fun _ => 0) := by
  intro u _ i
  have he : field L b 0 i = 0 := by simp [field,lap,outside,hz]
  rw [he]
  exact (hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt

theorem segment.pos (hx : segment L b s t x) (hb : Monotone b) (hz : b 0 = 0)
    (hi : 0 ≤ x s) (hr : r ∈ Icc s t) : 0 ≤ x r :=
  (zero_segment L hz s t).order hx hb hi hr

end Unified.Theory14.Killed

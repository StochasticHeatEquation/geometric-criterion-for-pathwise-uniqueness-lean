import Unified.Theory11.Flow

/-! A common cutoff with extra positive marks in the upper path.
Sublist order includes ties, silent marks, and marks at both endpoints. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Unified.Theory11
namespace DotCM.Cells
variable {D : Finset ℤ} {M : Model D} {c s t r : ℝ} {a b : State D}
  {X Y : ℝ → State D} {ms ns : List (Mark D)}

theorem segment_restrict (h : Segment M c s t X)
    {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : Segment M c u v X := by
  have hsub : Icc u v ⊆ Icc s t := Icc_subset_Icc hu hv
  exact fun w hw i => (h w (hsub hw) i).mono hsub

theorem follows_bounds (h : Follows M c t X ms s a) :
    s ≤ t ∧ ∀ m ∈ ms, s ≤ m.time := by
  induction ms generalizing s a with
  | nil =>
    rw [Follows] at h
    exact ⟨h.1, by simp⟩
  | cons m ms ih =>
    rw [Follows] at h
    obtain ⟨hm,f,_,_,_,ht⟩ := h
    obtain ⟨he,hl⟩ := ih ht
    refine ⟨hm.trans he,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with e|hk
    · subst k; exact hm
    · exact hm.trans (hl k hk)

theorem follows_cut (h : Follows M c t X ms s a)
    (hs : s ≤ r) (ht : r ≤ t) (hm : ∀ m ∈ ms, r ≤ m.time) :
    ∃ f, f s = a ∧ Segment M c s r f ∧ (∀ u ∈ Ico s r, X u = f u) ∧
      Follows M c t X ms r (f r) := by
  cases ms with
  | nil =>
    rw [Follows] at h
    refine ⟨X,h.2.1,segment_restrict h.2.2 le_rfl ht,fun _ _ => rfl,?_⟩
    rw [Follows]
    exact ⟨ht,rfl,segment_restrict h.2.2 hs le_rfl⟩
  | cons m ms =>
    rw [Follows] at h
    obtain ⟨_,f,ha,hf,he,hl⟩ := h
    have hr := hm m (by simp)
    refine ⟨f,ha,segment_restrict hf le_rfl hr,fun u hu => he u ⟨hu.1,hu.2.trans_le hr⟩,?_⟩
    rw [Follows]
    exact ⟨hr,f,rfl,segment_restrict hf hs le_rfl,fun u hu => he u ⟨hs.trans hu.1,hu.2⟩,hl⟩

theorem jump_increases (M : Model D) (m : Mark D) (x : State D) : x ≤ jump M m x := by
  intro i
  unfold jump
  apply le_add_of_nonneg_right
  split
  · exact div_nonneg (mul_nonneg (mul_nonneg m.pos.le (e_nonneg M i)) (M.nonneg _)) M.hl.le
  · exact le_rfl

theorem sublist_order (hc : 0 ≤ c) (h : ms.Sublist ns)
    (hx : Follows M c t X ms s a) (hy : Follows M c t Y ns s b) (hab : a ≤ b) :
    ∀ u ∈ Icc s t, X u ≤ Y u := by
  induction h generalizing s a b with
  | slnil => exact follows_order hc hx hy hab
  | cons m sub ih =>
    rw [Follows] at hy
    obtain ⟨hs,g,hb,hg,ey,ty⟩ := hy
    obtain ⟨ht,hmarks⟩ := follows_bounds ty
    obtain ⟨f,ha,hf,ex,tx⟩ := follows_cut hx hs ht (fun k hk => hmarks k (sub.subset hk))
    have fg := segment_order hc hf hg (by rw [ha,hb]; exact hab)
    intro u hu
    rcases lt_or_ge u m.time with hlt|hge
    · rw [ex u ⟨hu.1,hlt⟩,ey u ⟨hu.1,hlt⟩]
      exact fg u ⟨hu.1,hlt.le⟩
    · exact ih tx ty ((fg m.time ⟨hs,le_rfl⟩).trans (jump_increases M m _)) u ⟨hge,hu.2⟩
  | cons_cons m sub ih =>
    rw [Follows] at hx hy
    obtain ⟨hs,f,ha,hf,ex,tx⟩ := hx
    obtain ⟨_,g,hb,hg,ey,ty⟩ := hy
    have fg := segment_order hc hf hg (by rw [ha,hb]; exact hab)
    intro u hu
    rcases lt_or_ge u m.time with hlt|hge
    · rw [ex u ⟨hu.1,hlt⟩,ey u ⟨hu.1,hlt⟩]
      exact fg u ⟨hu.1,hlt.le⟩
    · exact ih tx ty (jump_order M m (fg m.time ⟨hs,le_rfl⟩)) u ⟨hge,hu.2⟩

/-- Compare states before applying a possibly discontinuous antitone payoff. -/
theorem ordered_limits (M : Model D) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (A B : ℕ → List (Mark D)) (x y : ℕ → ℝ → State D)
    (h : ∀ᶠ n in atTop, (A n).Sublist (B n) ∧
      Follows M (c n) t (x n) (A n) s a ∧ Follows M (c n) t (y n) (B n) s b)
    (hab : a ≤ b) (hst : s ≤ t) {u v : State D}
    (hu : Tendsto (fun n => x n t) atTop (𝓝 u))
    (hv : Tendsto (fun n => y n t) atTop (𝓝 v)) : u ≤ v := by
  apply le_of_tendsto_of_tendsto hu hv
  filter_upwards [h] with n hn
  exact sublist_order (hc n) hn.1 hn.2.1 hn.2.2 hab t ⟨hst,le_rfl⟩

end DotCM.Cells

#check @DotCM.Cells.sublist_order
#print axioms DotCM.Cells.sublist_order
#print axioms DotCM.Cells.ordered_limits

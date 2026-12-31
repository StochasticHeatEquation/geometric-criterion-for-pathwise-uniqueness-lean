import Unified.Theory11.Flow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} (P : Model D)

theorem drift_lipschitz (c : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (drift P c) := by
  obtain ⟨B,hB⟩ := P.lip
  let d := 2 * P.l ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨⟨4 / d + |c| * B, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hbound : 0 ≤ (4 / d + |c| * (B : ℝ)) * dist x y := by positivity
  apply (dist_pi_le_iff hbound).mpr
  intro i
  have h0 (k : ℤ) : |ext0 x k - ext0 y k| ≤ dist x y := by
    unfold ext0
    split
    · rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ _
    · simp
  have hi : |x i - y i| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  have ht : |heat P x i - heat P y i| ≤ 4 / d * dist x y := by
    unfold heat
    rw [← sub_div, abs_div, abs_of_nonneg hd, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd
    have hm := abs_le.mp (h0 (i.val - 1))
    have hp := abs_le.mp (h0 (i.val + 1))
    have h := abs_le.mp hi
    apply abs_le.mpr
    constructor <;> linarith
  have hb : |c * P.e i * P.b (x i) - c * P.e i * P.b (y i)| ≤
      |c| * B * dist x y := by
    rcases P.binary i with he | he
    · rw [he, mul_zero, zero_mul, zero_mul, sub_zero, abs_zero]
      positivity
    · rw [he, mul_one, ← mul_sub, abs_mul, mul_assoc, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        ((hB.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (dist_le_pi_dist x y i) B.val_nonneg)) (abs_nonneg _)
  rw [Real.dist_eq]
  change |drift P c x i - drift P c y i| ≤ (4 / d + |c| * B) * dist x y
  unfold drift
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add ht hb)

variable {P} {c s u t : ℝ} {x y : ℝ → State D}

theorem paste (hs : s ≤ u) (ht : u ≤ t) (hx : Segment P c s u x)
    (hy : Segment P c u t y) (he : x u = y u) :
    ∃ z : ℝ → State D, z s = x s ∧ Segment P c s t z := by
  let z : ℝ → State D := fun r => if r ≤ u then x r else y r
  have left (r) (h : r ∈ Icc s u) : z r = x r := ite_eq_left h.2
  have right (r) (h : r ∈ Icc u t) : z r = y r := by
    rcases h.1.eq_or_lt with hru | hru
    · subst r
      exact (left u ⟨hs,le_rfl⟩).trans he
    · exact ite_eq_right (not_le.mpr hru)
  have restrictArc {v w : ℝ} {f : ℝ → State D} (hf : Segment P c v w f)
      (hz : ∀ r ∈ Icc v w, z r = f r) : Segment P c v w z := by
    intro r hr i
    rw [hz r hr]
    exact (hf r hr i).congr_of_mem (fun q hq => congrFun (hz q hq) i) hr
  have hl := restrictArc hx left
  have hr := restrictArc hy right
  refine ⟨z, left s ⟨le_rfl,hs⟩, ?_⟩
  intro r h i
  rcases lt_trichotomy r u with hru | hru | hru
  · apply (hl r ⟨h.1,hru.le⟩ i).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hru)]
      with v hv hvu
    exact ⟨hv.1, le_of_lt hvu⟩
  · subst r
    exact ((hl u ⟨hs,le_rfl⟩ i).union (hr u ⟨le_rfl,ht⟩ i)).mono Icc_subset_Icc_union_Icc
  · apply (hr r ⟨hru.le,h.2⟩ i).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hru)]
      with v hv hvu
    exact ⟨le_of_lt hvu, hv.2⟩

/-- A common time step for all starting vectors. The radius grows with the
initial velocity, so no boundedness hypothesis on initial data is needed. -/
theorem uniform_step (P : Model D) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s ≤ t → t - s ≤ δ →
      ∀ a : State D, ∃ x : ℝ → State D, x s = a ∧ Segment P c s t x := by
  obtain ⟨K,hK⟩ := drift_lipschitz P c
  have hk : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  intro s t hst hδ a
  let R : ℝ≥0 := ‖drift P c a‖₊
  let L : ℝ≥0 := (K + 1) * R
  have hpic : IsPicardLindelof (fun _ : ℝ => drift P c)
      (⟨s,le_rfl,hst⟩ : Icc s t) a R 0 L K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ b hb
      have hdist := (hK.dist_le_mul b a).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hb) K.val_nonneg)
      calc
        _ ≤ dist (drift P c b) (drift P c a) + ‖drift P c a‖ := by
          simpa only [dist_zero_right] using dist_triangle (drift P c b) (drift P c a) 0
        _ ≤ (K : ℝ) * R + R := add_le_add hdist le_rfl
        _ = (L : ℝ) := by simp [L, add_mul]
    · change (L : ℝ) * max (t - s) (s - s) ≤ (R : ℝ) - ↑(0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hst), NNReal.coe_zero, sub_zero]
      calc
        _ ≤ (L : ℝ) * (1 / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδ L.val_nonneg
        _ = R := by
          simp only [L, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
          rw [mul_comm _ (R : ℝ), mul_assoc, mul_one_div, div_self hk.ne', mul_one]
  obtain ⟨x,hx,hd⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x,hx,fun v hv => hasDerivWithinAt_pi.mp (hd v hv)⟩

theorem segment_exists (P : Model D) (c : ℝ) (hst : s ≤ t) (a : State D) :
    ∃ x : ℝ → State D, x s = a ∧ Segment P c s t x := by
  obtain ⟨δ,hδ,step⟩ := uniform_step P c
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/δ)
  have bound := (div_lt_iff₀ hδ).mp hn
  clear hn
  induction n generalizing t with
  | zero => simp at bound; linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at bound
    by_cases short : t - s ≤ δ
    · exact step s t hst short a
    obtain ⟨f,fa,hf⟩ := ih (t := t - δ) (by linarith) (by linarith)
    obtain ⟨g,gb,hg⟩ := step (t - δ) t (by linarith) (by linarith) (f (t-δ))
    obtain ⟨z,hz,h⟩ := paste (by linarith) (by linarith) hf hg gb.symm
    exact ⟨z,hz.trans fa,h⟩

def Ordered (t : ℝ) : List (Mark D) → ℝ → Prop
  | [], s => s ≤ t
  | m :: ms, s => s ≤ m.time ∧ Ordered t ms m.time

variable {ms : List (Mark D)} {a : State D}

lemma Ordered.le_end (h : Ordered t ms s) : s ≤ t := by
  induction ms generalizing s with
  | nil => exact h
  | cons m ms ih =>
    rw [Ordered] at h
    exact h.1.trans (ih h.2)

lemma follows_eqOn (h : Follows P c t x ms s a) (times : Ordered t ms s) (he : EqOn y x (Icc s t)) :
    Follows P c t y ms s a := by
  induction ms generalizing s a with
  | nil =>
    rw [Follows] at h ⊢
    refine ⟨h.1, (he (left_mem_Icc.mpr h.1)).trans h.2.1, ?_⟩
    intro r hr i
    rw [he hr]
    exact (h.2.2 r hr i).congr_of_mem (fun q hq => congrFun (he hq) i) hr
  | cons m ms ih =>
    rw [Follows] at h ⊢
    obtain ⟨hs,f,fa,hf,hx,ht⟩ := h
    rw [Ordered] at times
    exact ⟨hs,f,fa,hf,fun r hr => (he ⟨hr.1,hr.2.le.trans times.2.le_end⟩).trans (hx r hr),
      ih ht times.2 (fun _ hq => he ⟨hs.trans hq.1,hq.2⟩)⟩

theorem follows_exists (P : Model D) (c : ℝ) (a : State D) (h : Ordered t ms s) :
    ∃ x, Follows P c t x ms s a := by
  induction ms generalizing s a with
  | nil =>
    obtain ⟨f,fa,hf⟩ := segment_exists P c h.le_end a
    exact ⟨f,by rw [Follows]; exact ⟨h.le_end,fa,hf⟩⟩
  | cons m ms ih =>
    rw [Ordered] at h
    obtain ⟨f,fa,hf⟩ := segment_exists P c h.1 a
    obtain ⟨g,hg⟩ := ih (jump P m (f m.time)) h.2
    refine ⟨fun r => if r < m.time then f r else g r, ?_⟩
    rw [Follows]
    exact ⟨h.1,f,fa,hf,fun _ hr => ite_eq_left hr.2,
      follows_eqOn hg h.2 (fun _ hr => ite_eq_right (not_lt.mpr hr.1))⟩

/-- Common lower and upper cutoffs. The intensity above the cap is retained
in the drift. The theorem holds for every common ordered list in the band. -/
theorem stable_cutoff_flow (P : Model D) (α : Stable.Index) {ε M : ℝ}
    (hε : 0 < ε) (hM : ε < M) (times : Ordered t ms s)
    {a b : State D} (hab : a ≤ b) :
    let C := (∫ z in Ioc ε M, z ∂Stable.marks α) + compensation α M
    ∃ x y, Follows P C t x ms s a ∧ Follows P C t y ms s b ∧
      (∀ u ∈ Icc s t, x u ≤ y u ∧ (0 ≤ a → 0 ≤ x u)) ∧
      (∀ z, Follows P C t z ms s a → EqOn z x (Icc s t)) ∧
      (∀ z, Follows P C t z ms s b → EqOn z y (Icc s t)) := by
  dsimp only
  rw [← compensation_split α hε hM]
  obtain ⟨x,hx⟩ := follows_exists P (compensation α ε) a times
  obtain ⟨y,hy⟩ := follows_exists P (compensation α ε) b times
  have hc := compensation_nonneg α hε
  exact ⟨x,y,hx,hy,cell_cutoff_order hc hx hy hab,
    fun _ hz => path_unique hc hz hx, fun _ hz => path_unique hc hz hy⟩

#print axioms drift_lipschitz
#print axioms segment_exists
#print axioms follows_exists
#print axioms stable_cutoff_flow

end Unified.Theory11

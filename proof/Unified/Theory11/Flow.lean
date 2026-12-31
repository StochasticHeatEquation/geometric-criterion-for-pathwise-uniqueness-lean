import Unified.Stable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Unified.Theory11

variable {D : Finset ℤ}
abbrev State (D : Finset ℤ) := ↥D → ℝ

structure Model (D : Finset ℤ) where
  l : ℝ
  hl : 0 < l
  e : ↥D → ℝ
  binary : ∀ i, e i = 0 ∨ e i = 1
  b : ℝ → ℝ
  mono : Monotone b
  lip : ∃ K : ℝ≥0, LipschitzWith K b
  nonneg : ∀ u, 0 ≤ b u
  zero : b 0 = 0

variable (P : Model D)

def ext0 (x : State D) (k : ℤ) : ℝ := if h : k ∈ D then x ⟨k,h⟩ else 0

def heat (x : State D) (i : ↥D) : ℝ :=
  (ext0 x (i.val - 1) + ext0 x (i.val + 1) - 2 * x i) / (2 * P.l ^ 2)

def drift (c : ℝ) (x : State D) (i : ↥D) : ℝ :=
  heat P x i - c * P.e i * P.b (x i)

lemma e_nonneg (i : ↥D) : 0 ≤ P.e i := by
  rcases P.binary i with h | h <;> simp [h]

/-- Includes a first contact at height zero and every positive spatial maximum. -/
theorem maximum_drift {x y : State D} {c : ℝ} (hc : 0 ≤ c) (i : ↥D)
    (hi : y i ≤ x i) (hm : ∀ j, x j - y j ≤ x i - y i) :
    drift P c x i ≤ drift P c y i := by
  have hn (k : ℤ) : ext0 x k - ext0 y k ≤ x i - y i := by
    unfold ext0
    split
    · exact hm _
    · linarith
  unfold drift heat
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hn (i.val - 1), hn (i.val + 1)]
  · exact mul_le_mul_of_nonneg_left (P.mono hi) (mul_nonneg hc (e_nonneg P i))

theorem contact {x y : State D} {c : ℝ} (hc : 0 ≤ c) (h : x ≤ y)
    (i : ↥D) (hi : x i = y i) : drift P c x i ≤ drift P c y i := by
  apply maximum_drift P hc i hi.ge
  intro j
  rw [hi, sub_self]
  exact sub_nonpos.mpr (h j)

lemma left_max {s t u d : ℝ} {f : ℝ → ℝ} (hs : s < u) (ht : u ≤ t)
    (hd : HasDerivWithinAt f d (Icc s t) u) (hm : ∀ r ∈ Icc s t, f r ≤ f u) :
    0 ≤ d := by
  have h : HasDerivWithinAt f d (Iio u) u := by
    apply hd.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
      with r hr hsr
    exact ⟨le_of_lt hsr, (show r < u from hr).le.trans ht⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    with r hr hsr
  have hru : r < u := hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨le_of_lt hsr, hru.le.trans ht⟩))
    (sub_nonpos.mpr hru.le)

/-- Coordinate equations on a closed inter-jump interval, with the left
state of the next jump as the endpoint. -/
def Segment (c s t : ℝ) (x : ℝ → State D) : Prop :=
  ∀ u ∈ Icc s t, ∀ i, HasDerivWithinAt (fun v => x v i) (drift P c (x u) i) (Icc s t) u

variable {P} {c s t : ℝ} {x y : ℝ → State D}

/-- A positive excursion would give a space-time maximum with positive
left derivative of the unperturbed difference. No strict initial gap is needed. -/
theorem segment_order (hc : 0 ≤ c) (hx : Segment P c s t x) (hy : Segment P c s t y)
    (h : x s ≤ y s) (r : ℝ) (hr : r ∈ Icc s t) : x r ≤ y r := by
  intro j
  by_contra! hj
  obtain ⟨δ, hδ, hd⟩ := exists_pos_mul_lt (sub_pos.mpr hj) (r - s)
  let F (i : ↥D) (u : ℝ) := x u i - y u i - (u - s) * δ
  have df (i : ↥D) (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt (F i) (drift P c (x u) i - drift P c (y u) i - 1 * δ)
        (Icc s t) u :=
    ((hx u hu i).sub (hy u hu i)).sub (((hasDerivWithinAt_id (x := u) (s := Icc s t)).sub_const s).mul_const δ)
  have hmax (i : ↥D) : ∃ u ∈ Icc s t, IsMaxOn (F i) (Icc s t) u :=
    isCompact_Icc.exists_isMaxOn ⟨r,hr⟩ (fun u hu => (df i u hu).continuousWithinAt)
  choose τ hτ hbest using hmax
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun k => F k (τ k))
    ⟨j, Finset.mem_univ _⟩
  have best (k : ↥D) (u : ℝ) (hu : u ∈ Icc s t) : F k u ≤ F i (τ i) :=
    (show F k u ≤ F k (τ k) from hbest k hu).trans (hi k (Finset.mem_univ _))
  have pos : 0 < F i (τ i) := lt_of_lt_of_le (sub_pos.mpr hd) (best j r hr)
  have hs : s < τ i := by
    apply lt_of_le_of_ne (hτ i).1
    intro he
    have h0 : F i s ≤ 0 := by simpa [F] using sub_nonpos.mpr (h i)
    exact pos.not_ge (he ▸ h0 : F i (τ i) ≤ 0)
  have hyx : y (τ i) i ≤ x (τ i) i := by
    have hh := mul_nonneg (sub_nonneg.mpr hs.le) hδ.le
    unfold F at pos
    linarith
  have hmaxi (k : ↥D) : x (τ i) k - y (τ i) k ≤ x (τ i) i - y (τ i) i :=
    by
      have hki := best k (τ i) (hτ i)
      unfold F at hki
      linarith
  have hle := maximum_drift P hc i hyx hmaxi
  have hge := left_max hs (hτ i).2 (df i _ (hτ i)) (best i)
  linarith

structure Mark (D : Finset ℤ) where
  time : ℝ
  site : ↥D
  z : ℝ
  pos : 0 < z

variable (P)

def jump (m : Mark D) (x : State D) (i : ↥D) : ℝ :=
  x i + if i = m.site then m.z * P.e i * P.b (x i) / P.l else 0

theorem jump_order (m : Mark D) : Monotone (jump P m) := by
  intro x y h i
  apply add_le_add (h i)
  split
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.mono (h i)) (mul_nonneg m.pos.le (e_nonneg P i))) P.hl.le
  · exact le_rfl

@[simp] theorem jump_zero (m : Mark D) : jump P m 0 = 0 := by
  funext i
  simp [jump, P.zero]

/-- Density-to-mass conversion cancels the grid denominator exactly. -/
theorem mass_increment (m : Mark D) (x : State D) :
    P.l * ∑ i, jump P m x i - P.l * ∑ i, x i =
      m.z * P.e m.site * P.b (x m.site) := by
  simp only [jump, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_add, add_sub_cancel_left]
  exact mul_div_cancel₀ _ P.hl.ne'

def compensation (a : Stable.Index) (ε : ℝ) : ℝ :=
  ∫ z in Ioi ε, z ∂Stable.marks a

theorem compensation_nonneg (a : Stable.Index) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ compensation a ε :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hz => hε.le.trans (le_of_lt hz))

theorem compensation_split (a : Stable.Index) {ε M : ℝ} (hε : 0 < ε) (hM : ε < M) :
    compensation a ε =
      (∫ z in Ioc ε M, z ∂Stable.marks a) + compensation a M := by
  have hi := Stable.large_first a hε
  unfold compensation
  rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (Stable.large_first a (hε.trans hM)),
    Ioc_union_Ioi_eq_Ioi hM.le]


/-- The list order resolves ties. The previous arc ends at its pre-jump
value and the next arc starts at the updated state, even for a final mark at t. -/
def Follows (c : ℝ) (t : ℝ) (X : ℝ → State D) :
    List (Mark D) → ℝ → State D → Prop
  | [], s, a => s ≤ t ∧ X s = a ∧ Segment P c s t X
  | m :: ms, s, a =>
    s ≤ m.time ∧ ∃ f : ℝ → State D, f s = a ∧ Segment P c s m.time f ∧
      (∀ u ∈ Ico s m.time, X u = f u) ∧
      Follows c t X ms m.time (jump P m (f m.time))

variable {P} {a b : State D} {ms : List (Mark D)}

theorem follows_order (hc : 0 ≤ c) (hx : Follows P c t x ms s a)
    (hy : Follows P c t y ms s b) (hab : a ≤ b) :
    ∀ u ∈ Icc s t, x u ≤ y u := by
  induction ms generalizing s a b with
  | nil =>
    rw [Follows] at hx hy
    exact segment_order hc hx.2.2 hy.2.2 (by rw [hx.2.1, hy.2.1]; exact hab)
  | cons m ms ih =>
    rw [Follows] at hx hy
    obtain ⟨hs, f, fa, hf, xf, fx⟩ := hx
    obtain ⟨_, g, gb, hg, yg, gy⟩ := hy
    have hfg := segment_order hc hf hg (by rw [fa, gb]; exact hab)
    intro u hu
    rcases lt_or_ge u m.time with hlt | hge
    · rw [xf u ⟨hu.1,hlt⟩, yg u ⟨hu.1,hlt⟩]
      exact hfg u ⟨hu.1,hlt.le⟩
    · exact ih fx gy (jump_order P m (hfg m.time ⟨hs, le_rfl⟩)) u ⟨hge,hu.2⟩

theorem follows_zero (hx : Follows P c t x ms s a) :
    Follows P c t (fun _ => 0) ms s 0 := by
  have zeroSeg (v w : ℝ) : Segment P c v w (fun _ => 0) := by
    intro u _ i
    have hd : drift P c 0 i = 0 := by
      simp [drift, heat, ext0, P.zero]
    rw [hd]
    exact hasDerivWithinAt_const _ _ _
  induction ms generalizing s a with
  | nil =>
    rw [Follows] at hx ⊢
    exact ⟨hx.1, rfl, zeroSeg _ _⟩
  | cons m ms ih =>
    rw [Follows] at hx ⊢
    obtain ⟨hs, f, _, _, _, htail⟩ := hx
    refine ⟨hs, fun _ => 0, rfl, zeroSeg _ _, fun _ _ => rfl, ?_⟩
    rw [jump_zero]
    exact ih htail

theorem cell_cutoff_order (hc : 0 ≤ c) (hx : Follows P c t x ms s a)
    (hy : Follows P c t y ms s b) (hab : a ≤ b) (u : ℝ) (hu : u ∈ Icc s t) :
    x u ≤ y u ∧ (0 ≤ a → 0 ≤ x u) :=
  ⟨follows_order hc hx hy hab u hu, fun ha => follows_order hc (follows_zero hx) hx ha u hu⟩

theorem path_unique (hc : 0 ≤ c) (hx : Follows P c t x ms s a)
    (hy : Follows P c t y ms s a) : EqOn x y (Icc s t) :=
  fun u hu => le_antisymm (follows_order hc hx hy le_rfl u hu)
    (follows_order hc hy hx le_rfl u hu)

theorem stable_order (α : Stable.Index) {ε M : ℝ} (hε : 0 < ε) (hM : ε < M)
    (hx : Follows P ((∫ z in Ioc ε M, z ∂Stable.marks α) + compensation α M) t x ms s a)
    (hy : Follows P ((∫ z in Ioc ε M, z ∂Stable.marks α) + compensation α M) t y ms s b)
    (hab : a ≤ b) (u : ℝ) (hu : u ∈ Icc s t) :
    x u ≤ y u ∧ (0 ≤ a → 0 ≤ x u) := by
  rw [← compensation_split α hε hM] at hx hy
  exact cell_cutoff_order (compensation_nonneg α hε) hx hy hab u hu

#print axioms maximum_drift
#print axioms segment_order
#print axioms mass_increment
#print axioms cell_cutoff_order
#print axioms path_unique
#print axioms stable_order

end Unified.Theory11

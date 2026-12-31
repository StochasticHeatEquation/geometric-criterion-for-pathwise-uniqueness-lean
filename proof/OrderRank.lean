import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Common increments preserve order pathwise on all sufficiently fine
   grids, even when the grid coefficients depend on the sample. The
   cutoff below only totalizes multiplication outside MemLp. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace OrderChain.Rank
abbrev H := Lp ℝ 2 (volume : Measure ℝ)
variable {m : ℕ} {T L : ℝ}
  {t : ℕ → ℕ → ℝ} {mesh : ℕ → ℝ} {β : Fin m → ℝ → ℝ}
  {g : ℕ → ℕ → Fin m → ℝ → ℝ}

structure Grid (T : ℝ) (t : ℕ → ℕ → ℝ) (mesh : ℕ → ℝ) : Prop where
  mem : ∀ n j, t n j ∈ Icc 0 T
  step : ∀ n j, dist (t n (j+1)) (t n j) ≤ mesh n
  small : Tendsto mesh atTop (𝓝 0)

def gain (t : ℕ → ℕ → ℝ) (β : Fin m → ℝ → ℝ)
    (g : ℕ → ℕ → Fin m → ℝ → ℝ) (n j : ℕ) (y : ℝ) : ℝ :=
  1 + ∑ i, g n j i y * (β i (t n (j+1)) - β i (t n j))

theorem all_cells (ht : Grid T t mesh) (hc : ∀ i, ContinuousOn (β i) (Icc 0 T))
    (hL : 0 ≤ L) (hb : ∀ n j i y, |g n j i y| ≤ L) :
    ∀ᶠ n in atTop, ∀ j y, gain t β g n j y ∈ Icc 0 2 := by
  let C : ℝ := (m:ℝ) * L + 1
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < 1/C := one_div_pos.mpr hC
  have hi : ∀ᶠ n in atTop, ∀ i j, |β i (t n (j+1)) - β i (t n j)| ≤ 1/C := by
    apply eventually_all.mpr
    intro i
    obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc i)) _ hδ
    filter_upwards [ht.small.eventually (gt_mem_nhds hd)] with n hn j
    rw [← Real.dist_eq]
    exact (h _ (ht.mem n _) _ (ht.mem n _) ((ht.step n j).trans_lt hn)).le
  filter_upwards [hi] with n hn j y
  have he : |∑ i, g n j i y * (β i (t n (j+1)) - β i (t n j))| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b:=∑ _i : Fin m, L*(1/C)) (Finset.sum_le_sum fun i _ => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul (hb n j i y) (hn i j) (abs_nonneg _) hL
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc,mul_one]
    rw [div_le_iff₀ hC,one_mul]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  unfold gain
  constructor <;> linarith

def act (r : ℝ → ℝ) (x : H) : H := by
  classical
  exact if h : MemLp (fun y => r y * x y) 2 volume then h.toLp _ else 0

lemma act_ae {r : ℝ → ℝ} {D : ℝ} (hr : Measurable r) (hb : ∀ y, |r y| ≤ D) (x : H) :
    ⇑(act r x) =ᵐ[volume] fun y => r y * x y := by
  classical
  have h : MemLp (fun y => r y * x y) 2 volume := by
    apply (Lp.memLp x).of_le_mul (c:=D) (hr.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    exact ae_of_all _ fun y => by
      change ‖r y * x y‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  rw [act,dite_eq_left h]
  exact h.coeFn_toLp

lemma gain_meas (hm : ∀ n j i, Measurable (g n j i)) (n j : ℕ) :
    Measurable (gain t β g n j) := by
  unfold gain
  refine measurable_const.add ?_
  exact Finset.measurable_fun_sum Finset.univ (f:=fun i y => g n j i y *
    (β i (t n (j+1)) - β i (t n j))) fun i _ => (hm n j i).mul measurable_const

/-- No clipping of a Brownian increment, even on the coarse grids. -/
lemma gain_act (hm : ∀ n j i, Measurable (g n j i))
    (hb : ∀ n j i y, |g n j i y| ≤ L) (n j : ℕ) (x : H) :
    ⇑(act (gain t β g n j) x) =ᵐ[volume] fun y => gain t β g n j y * x y := by
  apply act_ae (D:=|1| + ∑ i, L * |β i (t n (j+1)) - β i (t n j)|) (gain_meas hm n j)
  intro y
  unfold gain
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb n j i y) (abs_nonneg _)

lemma act_order {r : ℝ → ℝ} (hr : Measurable r) (hb : ∀ y, r y ∈ Icc 0 2)
    {x z : H} (hx : 0 ≤ x) (hz : x ≤ z) :
    0 ≤ act r x ∧ act r x ≤ act r z := by
  have hb' (y) : |r y| ≤ 2 := by rw [abs_of_nonneg (hb y).1]; exact (hb y).2
  have h₀ := Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
  constructor
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [h₀,(Lp.coeFn_le _ _).mpr hx,act_ae hr hb' x] with y h0 h1 h2
    rw [h0,Pi.zero_apply] at h1
    rw [h0,Pi.zero_apply,h2]
    exact mul_nonneg (hb y).1 h1
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [(Lp.coeFn_le _ _).mpr hz,act_ae hr hb' x,act_ae hr hb' z] with y h1 h2 h3
  rw [h2,h3]
  exact mul_le_mul_of_nonneg_left h1 (hb y).1

def Preserves (A B : H → H) : Prop :=
  ∀ x z, 0 ≤ x → x ≤ z → 0 ≤ A x ∧ A x ≤ B z

/-- A sufficient kernel condition for the two heat steps. -/
lemma kernel_step {A B : H → H} {k l : ℝ → ℝ → ℝ}
    (ha : ∀ x, ∀ᵐ y ∂volume, A x y = ∫ z, k y z * x z)
    (hb : ∀ x, ∀ᵐ y ∂volume, B x y = ∫ z, l y z * x z)
    (hk : ∀ᵐ y ∂volume, MemLp (k y) 2 volume ∧ MemLp (l y) 2 volume ∧
      ∀ᵐ z ∂volume, 0 ≤ k y z ∧ k y z ≤ l y z) : Preserves A B := by
  intro x z hx hz
  have hn : ∀ᵐ y ∂volume, 0 ≤ x y := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hx,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
      with y h0 h1
    rw [h1,Pi.zero_apply] at h0
    exact h0
  constructor
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha x,hk,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y h1 h2 h0
    rw [h1,h0,Pi.zero_apply]
    apply integral_nonneg_of_ae
    filter_upwards [hn,h2.2.2] with r h3 h4 using mul_nonneg h4.1 h3
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [ha x,hb z,hk] with y h1 h2 h3
  rw [h1,h2]
  apply integral_mono_ae (h3.1.integrable_mul (Lp.memLp x)) (h3.2.1.integrable_mul (Lp.memLp z))
  filter_upwards [hn,(Lp.coeFn_le _ _).mpr hz,h3.2.2] with r h4 h5 h6
  exact mul_le_mul h6.2 h5 h4 (h6.1.trans h6.2)

abbrev Step := ℕ → ℕ → H → H
abbrev Input := ℕ → ℕ → H

def scheme (t : ℕ → ℕ → ℝ) (β : Fin m → ℝ → ℝ)
    (g : ℕ → ℕ → Fin m → ℝ → ℝ) (A : Step) (a : Input) (x : H) (n : ℕ) : ℕ → H
  | 0 => x
  | j+1 => A n j (act (gain t β g n j) (scheme t β g A a x n j)) + a n j

theorem eventual_order (ht : Grid T t mesh) (hc : ∀ i, ContinuousOn (β i) (Icc 0 T))
    (hL : 0 ≤ L) (hb : ∀ n j i y, |g n j i y| ≤ L) (hm : ∀ n j i, Measurable (g n j i))
    {A B : Step} (hA : ∀ n j, Preserves (A n j) (B n j))
    {a b : Input} (ha : ∀ n j, 0 ≤ a n j ∧ a n j ≤ b n j) {x z : H}
    (hx : 0 ≤ x) (hz : x ≤ z) :
    ∀ᶠ n in atTop, ∀ j, 0 ≤ scheme t β g A a x n j ∧
      scheme t β g A a x n j ≤ scheme t β g B b z n j := by
  filter_upwards [all_cells ht hc hL hb] with n hn j
  induction j with
  | zero => exact ⟨hx,hz⟩
  | succ j ih =>
    have h : Measurable (gain t β g n j) := gain_meas hm n j
    have hr := act_order h (hn j) ih.1 ih.2
    have hs := hA n j _ _ hr.1 hr.2
    rw [scheme,scheme]
    exact ⟨add_nonneg hs.1 (ha n j).1,add_le_add hs.2 (ha n j).2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem limit_order {X Z : ℕ → Ω → H} {u v : Ω → H}
    (hu : TendstoInMeasure P X atTop u) (hv : TendstoInMeasure P Z atTop v)
    (ho : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 ≤ X n ω ∧ X n ω ≤ Z n ω) :
    ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ v ω := by
  obtain ⟨k,hk,h₁⟩ := hu.exists_seq_tendsto_ae
  obtain ⟨l,hl,h₂⟩ := (hv.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ho] with ω hu' hv' h
  have ht := hu'.comp hl.tendsto_atTop
  have he := (hk.tendsto_atTop.comp hl.tendsto_atTop).eventually h
  exact ⟨ge_of_tendsto ht (he.mono fun _ H => H.1),
    le_of_tendsto_of_tendsto ht hv' (he.mono fun _ H => H.2)⟩

/-- The common path and the common coefficient family occur only once.
    The two convergence premises still require an Itô approximation proof.
    N can select the endpoint of any deterministic observation grid. -/
theorem same_paths {β : Ω → Fin m → ℝ → ℝ} {g : Ω → ℕ → ℕ → Fin m → ℝ → ℝ}
    (ht : Grid T t mesh) (hc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (β ω i) (Icc 0 T))
    (hL : 0 ≤ L) (hb : ∀ᵐ ω ∂P, ∀ n j i y, |g ω n j i y| ≤ L)
    (hm : ∀ᵐ ω ∂P, ∀ n j i, Measurable (g ω n j i))
    {A B : Step} (hA : ∀ n j, Preserves (A n j) (B n j))
    {a b : Ω → Input} (ha : ∀ᵐ ω ∂P, ∀ n j, 0 ≤ a ω n j ∧ a ω n j ≤ b ω n j)
    {x z u v : Ω → H} (hx : ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ z ω) (N : ℕ → ℕ)
    (hu : TendstoInMeasure P (fun n ω => scheme t (β ω) (g ω) A (a ω) (x ω) n (N n)) atTop u)
    (hv : TendstoInMeasure P (fun n ω => scheme t (β ω) (g ω) B (b ω) (z ω) n (N n)) atTop v) :
    ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ v ω := by
  apply limit_order hu hv
  filter_upwards [hc,hb,hm,ha,hx] with ω hc' hb' hm' ha' hx'
  exact (eventual_order ht hc' hL hb' hm' hA ha' hx'.1 hx'.2).mono fun n h => h (N n)

end OrderChain.Rank

#check OrderChain.Rank.same_paths
#print axioms OrderChain.Rank.kernel_step
#print axioms OrderChain.Rank.eventual_order
#print axioms OrderChain.Rank.same_paths

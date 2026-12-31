import Unified.DotTakeover.G23Tight
import Unified.DotTakeover.G23Weak
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
namespace G23.Fields
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
set_option maxHeartbeats 800000

variable {γ : ℝ}

theorem power_diff (hg : 0 < γ) (hg' : γ ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |s^γ - t^γ| ≤ |s-t|^γ := by
  have one (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : v^γ-u^γ ≤ (v-u)^γ := by
    have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr huv) hu hg.le hg'
    rw [sub_add_cancel] at h
    exact sub_le_iff_le_add.mpr h
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht h hg.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact one t s ht h
  · rw [abs_sub_comm (s^γ),abs_sub_comm s,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs h hg.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact one s t hs h

def regular (hg : 0 < γ) (hg' : γ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {A : Set ℝ} (ha : MeasurableSet A) : Coeff γ where
  val y r := if y ∈ A then (r+ξ)^γ - ξ^γ else 0
  meas := by
    apply Measurable.ite (measurable_fst ha)
    · exact (((measurable_snd.max measurable_const).add measurable_const).pow_const γ).sub
        measurable_const
    · exact measurable_const
  zero y := by simp
  holder y a b ha' hb' := by
    by_cases hy : y ∈ A
    · simp only [if_pos hy,sub_sub_sub_cancel_right]
      simpa only [add_sub_add_right_eq_sub] using
        power_diff hg hg' (add_nonneg ha' hξ) (add_nonneg hb' hξ)
    · simp only [if_neg hy,sub_self,abs_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _

def power (hg : 0 < γ) (hg' : γ ≤ 1) : Coeff γ :=
  regular hg hg' (le_refl (0:ℝ)) MeasurableSet.univ

theorem regular_field (hg : 0 < γ) (hg' : γ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {A : Set ℝ} (ha : MeasurableSet A) (y u : ℝ × ℝ → ℝ) (s : ℝ × ℝ) :
    (regular hg hg' hξ ha).field y u s =
      A.indicator (fun _ => (max 0 (u s) + ξ)^γ-ξ^γ) (y s) := by
  simp only [Coeff.field,regular,Set.indicator,max_comm (u s) 0]

theorem power_field (hg : 0 < γ) (hg' : γ ≤ 1)
    (y u : ℝ × ℝ → ℝ) (s : ℝ × ℝ) :
    (power hg hg').field y u s = (max 0 (u s))^γ := by
  simp [power,regular_field,Real.zero_rpow hg.ne']

theorem regular_limit (hg : 0 < γ) (hg' : γ ≤ 1) {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n)
    (h0 : Tendsto ξ atTop (𝓝 0)) {A : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n))
    (ex : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ A n)
    (y r : ℝ) (_ : 0 ≤ r) :
    Tendsto (fun n => (regular hg hg' (hξ n) (ha n)).val y r) atTop
      (𝓝 ((power hg hg').val y r)) := by
  have h := ((tendsto_const_nhds (x := r)).add h0).rpow_const (.inr hg.le)
  have lim := h.sub (h0.rpow_const_nhds_zero hg)
  have e : (power hg hg').val y r = (r+0)^γ-0 := by
    simp [power,regular,Real.zero_rpow hg.ne']
  rw [e]
  refine lim.congr' ?_
  filter_upwards [ex (|y|+1) (by positivity)] with n hn
  have hy := hn (show y ∈ Icc (-(|y|+1)) (|y|+1) from abs_le.mp (by linarith))
  simp only [regular,if_pos hy]

theorem between_powers {a b : ℝ} (ha : 0 ≤ a) (lo : 1 ≤ b) (hi : b ≤ 2) :
    a^b ≤ a^(1:ℝ)+a^(2:ℝ) := by
  rcases le_total a 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge' ha h zero_le_one lo).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hi).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha _))

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

theorem mem_middle {u : S → ℝ} (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2)
    (qt : q ≠ ∞) (h1 : MemLp u 1 μ) (h2 : MemLp u 2 μ) : MemLp u q μ := by
  have q0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ q))
  have a := h1.integrable_norm_rpow one_ne_zero ENNReal.one_ne_top
  have b := h2.integrable_norm_rpow (by norm_num) (by simp)
  rw [← integrable_norm_rpow_iff h1.aestronglyMeasurable q0 qt]
  refine (a.add b).mono'
    ((h1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simpa using between_powers (norm_nonneg (u s)) lo hi

theorem dist_power {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (u v : Lp ℝ r μ) :
    dist u v ^ r.toReal = ∫ s, ‖u s - v s‖ ^ r.toReal ∂μ := by
  have r0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ r))
  have hm := (Lp.memLp u).sub (Lp.memLp v)
  have nn : 0 ≤ ∫ s, ‖u s - v s‖ ^ r.toReal ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.dist_def,MemLp.eLpNorm_eq_integral_rpow_norm r0 hr hm]
  simp only [Pi.sub_apply]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg nn _),
    Real.rpow_inv_rpow nn (ENNReal.toReal_pos r0 hr).ne']

theorem dist_middle {u v : Lp ℝ q μ} {u₁ v₁ : Lp ℝ 1 μ} {u₂ v₂ : Lp ℝ 2 μ}
    (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞)
    (a : ⇑u =ᵐ[μ] ⇑u₁) (b : ⇑v =ᵐ[μ] ⇑v₁)
    (c : ⇑u =ᵐ[μ] ⇑u₂) (d : ⇑v =ᵐ[μ] ⇑v₂) :
    dist u v ^ q.toReal ≤ dist u₁ v₁ ^ (1 : ℝ≥0∞).toReal +
      dist u₂ v₂ ^ (2 : ℝ≥0∞).toReal := by
  rw [dist_power qt,dist_power ENNReal.one_ne_top,dist_power (by simp : (2:ℝ≥0∞) ≠ ∞)]
  have e := ((Lp.memLp u₁).sub (Lp.memLp v₁)).integrable_norm_rpow
    one_ne_zero ENNReal.one_ne_top
  have f := ((Lp.memLp u₂).sub (Lp.memLp v₂)).integrable_norm_rpow (by norm_num) (by simp)
  have g := ((Lp.memLp u).sub (Lp.memLp v)).integrable_norm_rpow
    (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ q))) qt
  simp only [Pi.sub_apply] at e f g
  rw [← integral_add e f]
  apply integral_mono_ae g (e.add f)
  filter_upwards [a,b,c,d] with s ha hb hc hd
  simp only [Pi.add_apply,Pi.sub_apply,← ha,← hb,← hc,← hd]
  simpa using between_powers (norm_nonneg (u s-v s)) lo hi

/-- The subtype presentation records exactly the two restriction norms.
    Equality on all slabs identifies the a.e. class, without a choice of
    representatives for random fields. Slab 0 denotes Q_1. -/
abbrev E (M : ℕ → Measure S) :=
  {u : ∀ T, Lp ℝ 1 (M T) × Lp ℝ 2 (M T) //
    ∃ f : S → ℝ, Measurable f ∧ ∀ T, ⇑(u T).1 =ᵐ[M T] f ∧ ⇑(u T).2 =ᵐ[M T] f}

abbrev F (M : ℕ → Measure S) (r : ℝ≥0∞) :=
  {u : ∀ T, Lp ℝ r (M T) // ∃ f : S → ℝ, Measurable f ∧ ∀ T, ⇑(u T) =ᵐ[M T] f}

def slabs (T : ℕ) : Measure (ℝ × ℝ) :=
  volume.restrict {z : ℝ × ℝ | z.1 ∈ Ioo 0 ((T:ℝ)+1)}

variable {M : ℕ → Measure S}

theorem same (u : E M) (T : ℕ) : ⇑(u.val T).1 =ᵐ[M T] ⇑(u.val T).2 := by
  obtain ⟨_,_,h⟩ := u.property
  exact (h T).1.trans (h T).2.symm

def restrictJ (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞) (T : ℕ)
    (u : E M) : Lp ℝ q (M T) :=
  (mem_middle lo hi qt (Lp.memLp (u.val T).1)
    ((Lp.memLp (u.val T).2).ae_eq (same u T).symm)).toLp _

theorem restrictJ_ae (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞)
    (T : ℕ) (u : E M) : ⇑(restrictJ lo hi qt T u) =ᵐ[M T] ⇑(u.val T).1 :=
  MemLp.coeFn_toLp _

theorem continuous_restrictJ (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞)
    (T : ℕ) : Continuous (restrictJ (M := M) lo hi qt T) := by
  rw [continuous_iff_continuousAt]
  intro u
  have h : Continuous (fun x : E M => x.val T) :=
    (continuous_apply T).comp continuous_subtypeVal
  have h1 := tendsto_iff_dist_tendsto_zero.mp (h.fst.tendsto u)
  have h2 := tendsto_iff_dist_tendsto_zero.mp (h.snd.tendsto u)
  have bound := (h1.rpow_const_nhds_zero (by simp : 0 < (1:ℝ≥0∞).toReal)).add
    (h2.rpow_const_nhds_zero (by norm_num : 0 < (2:ℝ≥0∞).toReal))
  rw [zero_add] at bound
  have hq : 0 < q.toReal := zero_lt_one.trans_le lo
  have hmid : Tendsto (fun x => dist (restrictJ lo hi qt T x) (restrictJ lo hi qt T u)
      ^ q.toReal) (𝓝 u) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
      (fun _ => Real.rpow_nonneg dist_nonneg _) ?_
    intro x
    have a := restrictJ_ae lo hi qt T x
    have b := restrictJ_ae lo hi qt T u
    exact dist_middle lo hi qt a b (a.trans (same x T)) (b.trans (same u T))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.rpow_rpow_inv dist_nonneg hq.ne'] using
    hmid.rpow_const_nhds_zero (inv_pos.mpr hq)

variable (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞)
  (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ) {y : S → ℝ} (hy : Measurable y)

def act (c : Coeff γ) (u : E M) : F M p :=
  ⟨fun T => c.lift hg eq hy (restrictJ lo hi qt T u), by
    obtain ⟨f,hf,samef⟩ := u.property
    refine ⟨c.field y f,c.meas.comp (hy.prodMk hf),?_⟩
    intro T
    refine (c.lift_ae hg eq hy _).trans ?_
    filter_upwards [(restrictJ_ae lo hi qt T u).trans (samef T).1] with z hz
    simp only [Coeff.field,hz]⟩

theorem act_limit (hp : p ≠ ∞) (c : ℕ → Coeff γ) (b : Coeff γ)
    (pt : ∀ z r, 0 ≤ r → Tendsto (fun n => (c n).val z r) atTop (𝓝 (b.val z r)))
    {D : Type*} {L : Filter D} {n : D → ℕ} (hn : Tendsto n L atTop)
    {u : D → E M} {x : E M} (hu : Tendsto u L (𝓝 x)) :
    Tendsto (fun z => act lo hi qt hg eq hy (c (n z)) (u z)) L
      (𝓝 (act lo hi qt hg eq hy b x)) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro T
  let X := restrictJ lo hi qt T x
  let V := fun z => restrictJ lo hi qt T (u z)
  have hv : Tendsto V L (𝓝 X) := ((continuous_restrictJ lo hi qt T).tendsto x).comp hu
  have small := (tendsto_iff_dist_tendsto_zero.mp hv).rpow_const_nhds_zero hg
  have fixed := tendsto_iff_dist_tendsto_zero.mp
    ((Coeff.lift_tendsto c b pt hg eq hp hy X).comp hn)
  have upper := small.add fixed
  rw [zero_add] at upper
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) ?_
  intro z
  exact (dist_triangle ((c (n z)).lift hg eq hy (V z))
    ((c (n z)).lift hg eq hy X) (b.lift hg eq hy X)).trans
    (add_le_add ((c (n z)).lift_dist hg eq hy (V z) X) le_rfl)

abbrev Observed (M : ℕ → Measure S) (m : ℕ) := (Fin m → E M) × (ℕ → ℝ)
abbrev Extended (M : ℕ → Measure S) (m : ℕ) (p : ℝ≥0∞) :=
  Observed M m × (Fin m → F M p)

variable {m : ℕ}
def appendField (c : Coeff γ) (a : Observed M m) : Extended M m p :=
  (a,fun i => act lo hi qt hg eq hy c (a.1 i))

theorem along (hp : p ≠ ∞) (c : ℕ → Coeff γ) (b : Coeff γ)
    (pt : ∀ z r, 0 ≤ r → Tendsto (fun n => (c n).val z r) atTop (𝓝 (b.val z r)))
    (x : Observed M m) :
    Tendsto (fun a : ℕ × Observed M m => appendField lo hi qt hg eq hy (c a.1) a.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (appendField lo hi qt hg eq hy b x)) := by
  apply Tendsto.prodMk_nhds tendsto_snd
  apply tendsto_pi_nhds.mpr
  intro i
  exact act_limit lo hi qt hg eq hy hp c b pt tendsto_fst
    ((((continuous_apply i).comp continuous_fst).tendsto x).comp tendsto_snd)

theorem continuous_append (hp : p ≠ ∞) (b : Coeff γ) :
    Continuous (appendField (M := M) (m := m) lo hi qt hg eq hy b) := by
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto _ (𝓝 x) (𝓝 _)
  apply Tendsto.prodMk_nhds tendsto_id
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro T
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun a : Observed M m => restrictJ lo hi qt T (a.1 i)) :=
    (continuous_restrictJ lo hi qt _).comp ((continuous_apply i).comp continuous_fst)
  have h := (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto x)).rpow_const_nhds_zero hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun a => b.lift_dist hg eq hy (restrictJ lo hi qt T (a.1 i)) (restrictJ lo hi qt T (x.1 i)))

theorem coefficient_field_convergence [MeasurableSpace (Observed M m)]
    [OpensMeasurableSpace (Observed M m)] [HasOuterApproxClosed (Observed M m)]
    [MeasurableSpace (Extended M m p)] [BorelSpace (Extended M m p)]
    (hp : p ≠ ∞) (c : ℕ → Coeff γ) (b : Coeff γ)
    (pt : ∀ z r, 0 ≤ r → Tendsto (fun n => (c n).val z r) atTop (𝓝 (b.val z r)))
    {ν : ℕ → ProbabilityMeasure (Observed M m)} {π : ProbabilityMeasure (Observed M m)}
    (law : Tendsto ν atTop (𝓝 π)) :
    Tendsto (fun n => (ν n).map (appendField lo hi qt hg eq hy (c n))) atTop
      (𝓝 (π.map (appendField lo hi qt hg eq hy b))) :=
  varying_map law _ _
    (fun n => (continuous_append lo hi qt hg eq hy hp (c n)).measurable)
    (continuous_append lo hi qt hg eq hy hp b).measurable
    (along lo hi qt hg eq hy hp c b pt)

#print axioms power_diff
#print axioms regular_limit
#print axioms continuous_restrictJ
#print axioms act_limit
#print axioms coefficient_field_convergence
end G23.Fields

import G23OriginalLimit
import Unified.Local16.StrongCoefficient

/- Single-coordinate regularization limit needed by the hit estimate.
   Adapted from Actual/Coordinates, Motion and Transport at 710c9d1.
   The finite stencil is fixed at power for every n. Only the target
   in the approximation probability uses the varying coefficient. -/
noncomputable section
open Filter Set MeasureTheory Unified Unified.Mild
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude realRead)
open SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace HitLimit27
open Unified.Local16.Strong (Fixed)
set_option maxHeartbeats 1100000

variable {a γ : ℝ} {g : Test}
    {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}

def Exhausts (c : ℕ → Fixed a) : Prop :=
  Tendsto (fun n => (c n).ξ) atTop (𝓝 0) ∧
    ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ (c n).A

def Toward (b : ℕ → Scheme a) (γ : ℝ) : Prop :=
  ∀ y : ℝ, ∀ r : ℝ≥0, Tendsto (fun n => finalValue (b n) γ y r) atTop
    (𝓝 (finalValue (.power (α:=a)) γ y r))

theorem toward_power {c : ℕ → Fixed a} (h : Exhausts c) (hg : 0 < γ) :
    Toward (fun n => (c n).scheme) γ := by
  classical
  intro y r
  have hm : ∀ᶠ n in atTop, y ∈ (c n).A := by
    filter_upwards [h.2 (|y|+1) (by positivity)] with n hn
    exact hn (abs_le.mp (le_add_of_nonneg_right zero_le_one))
  have hh := (((tendsto_const_nhds (x:=(r:ℝ))).add h.1).rpow_const (p:=γ)
    (.inr hg.le)).sub (h.1.rpow_const (p:=γ) (.inr hg.le))
  rw [add_zero,Real.zero_rpow hg.ne',sub_zero] at hh
  simp only [finalValue,amplitude,Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg r) _)]
  apply hh.congr'
  filter_upwards [hm] with n hn
  have hnn : 0 ≤ ((r:ℝ)+(c n).ξ)^γ - (c n).ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow (c n).pos.le
      (le_add_of_nonneg_left (NNReal.coe_nonneg r)) hg.le)
  simp [Fixed.scheme,amplitude,hn,Real.coe_toNNReal _ hnn]

theorem Toward.subseq {b : ℕ → Scheme a} (h : Toward b γ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Toward (b ∘ φ) γ :=
  fun y r => (h y r).comp hφ.tendsto_atTop

theorem uniform_target_diff (b : Scheme a) (h : Admissible a γ)
    {M : ℝ} (hm : ∀ z, ‖g z‖ ≤ M) (x y : E) (z : Plane) :
    ‖target b γ g read x z - target b γ g read y z‖ₑ^a ≤
      ENNReal.ofReal M ^ a * (‖realRead read x z - realRead read y z‖ₑ +
        ‖realRead read x z - realRead read y z‖ₑ^2) := by
  have ht := ((pt_conv (g:=g) (read:=read) b h.pos x z).sub
    (pt_conv (g:=g) (read:=read) b h.pos y z)).eNorm
  exact le_of_tendsto' ((ENNReal.continuous_rpow_const (y:=a)).continuousAt.tendsto.comp ht)
    (fun k => diff_clip (read:=read) b h.pos h.sub.le (zero_lt_one.trans h.lower)
      h.low h.high hm k x y z)

theorem target_motion (h : Admissible a γ) (hg : Good g) (hr : Coords read)
    (x : E) (T : ℝ≥0) {ι : Type*} {l : Filter ι} {u : ι → E}
    (hu : Tendsto u l (𝓝 x)) (b : ι → Scheme a) :
    Tendsto (fun i => gap a T (target (b i) γ g read (u i))
      (target (b i) γ g read x)) l (𝓝 0) := by
  have ha := zero_lt_one.trans h.lower
  obtain ⟨M,hM⟩ := hg.2
  have hM' : ENNReal.ofReal M ^ a ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg ha.le ENNReal.ofReal_ne_top).ne
  have hb := ENNReal.Tendsto.const_mul (((hr.l1 x T).comp hu).add ((hr.square x T).comp hu))
    (Or.inr hM')
  rw [add_zero,mul_zero] at hb
  simp only [gap_eq ha (target_meas _ h.pos hg hr _) (target_meas _ h.pos hg hr _)]
  apply power_small ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) ?_
  intro i
  have h1 : Measurable (realRead read (u i)) :=
    NNReal.continuous_coe.measurable.comp (hr.borel (u i))
  have h2 : Measurable (realRead read x) :=
    NNReal.continuous_coe.measurable.comp (hr.borel x)
  refine (lintegral_mono (μ:=Clock.spaceTime T)
    (uniform_target_diff (read:=read) (b i) h hM (u i) x)).trans ?_
  rw [lintegral_const_mul' _ _ hM',lintegral_add_left
    (f:=fun z => ‖realRead read (u i) z - realRead read x z‖ₑ) (h1.sub h2).eNorm]
  exact le_rfl

theorem fixed_target {b : ℕ → Scheme a} (hc : Toward b γ)
    (h : Admissible a γ) (hg : Good g) (hr : Coords read) (x : E) (T : ℝ≥0) :
    Tendsto (fun n => gap a T (target (b n) γ g read x)
      (target (.power (α:=a)) γ g read x)) atTop (𝓝 0) := by
  have ha := zero_lt_one.trans h.lower
  obtain ⟨M,hM⟩ := hg.2
  have hm : Measurable (realRead read x) := NNReal.continuous_coe.measurable.comp (hr.borel x)
  have hfin : ((2 * ENNReal.ofReal M)^a) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ha.le (by finiteness)
  refine gap_dct ha (fun n => target_meas (b n) h.pos hg hr x)
    (target_meas _ h.pos hg hr x)
    (fun z => (2 * ENNReal.ofReal M)^a * (‖realRead read x z‖ₑ + ‖realRead read x z‖ₑ^2))
    ?_ ?_ ?_
  · rw [lintegral_const_mul' _ _ hfin.ne,lintegral_add_left hm.eNorm]
    exact (ENNReal.mul_lt_top hfin (ENNReal.add_lt_top.mpr
      ⟨(hr.integrable x _ T.val_nonneg).hasFiniteIntegral,hr.finite x T⟩)).ne
  · intro n
    filter_upwards with z
    have ht (c : Scheme a) : ‖target c γ g read x z‖ₑ ≤
        ENNReal.ofReal M * ‖realRead read x z‖ₑ ^ γ :=
      le_of_tendsto' (pt_conv (g:=g) (read:=read) c h.pos x z).eNorm
        (fun k => clip_bound (read:=read) c h.pos h.sub.le hM k x z)
    have hb := eNorm_sub_le.trans (add_le_add (ht (b n)) (ht .power))
    rw [← two_mul,← mul_assoc] at hb
    refine (ENNReal.rpow_le_rpow hb ha.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    exact mul_le_mul' le_rfl (power_le h.low h.high _)
  · filter_upwards with z
    exact tendsto_const_nhds.mul (hc z.2 (read x z.1.toNNReal z.2))

theorem joint_target {b : ℕ → Scheme a} (hc : Toward b γ)
    (h : Admissible a γ) (hg : Good g) (hr : Coords read) (x : E) (T : ℝ≥0) :
    Tendsto (fun z : ℕ × E => gap a T (target (b z.1) γ g read z.2)
      (target (.power (α:=a)) γ g read x)) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
  have hs := (target_motion h hg hr x T (tendsto_snd (f:=(atTop : Filter ℕ)))
    (fun z => b z.1)).add ((fixed_target hc h hg hr x T).comp tendsto_fst)
  rw [zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => bot_le) fun z => ?_
  exact gap_tri h.lower.le _ _ (target (b z.1) γ g read x) _

end HitLimit27

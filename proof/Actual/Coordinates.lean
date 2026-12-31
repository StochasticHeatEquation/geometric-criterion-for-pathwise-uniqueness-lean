import Actual.Clips
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
variable {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}
    {a γ : ℝ} {g : Test} {T : ℝ≥0}

abbrev Plane := ℝ × ℝ

/-- Local L¹∩L² topology on representatives. No joint choice in e is required. -/
structure Coords (read : E → ℝ≥0 → ℝ → ℝ≥0) : Prop extends L1Read read where
  borel : ∀ e, Measurable fun z : Plane => read e z.1.toNNReal z.2
  finite : ∀ e T, (∫⁻ z, ‖realRead read e z‖ₑ^2 ∂Clock.spaceTime T) < ∞
  square : ∀ e T, Tendsto (fun u =>
    ∫⁻ z, ‖realRead read u z - realRead read e z‖ₑ^2 ∂Clock.spaceTime T) (𝓝 e) (𝓝 0)

def part (b : Scheme a) (γ : ℝ) (g : Test) (read : E → ℝ≥0 → ℝ → ℝ≥0) (k : ℕ)
    (x : E) (z : Plane) : ℝ :=
  g (z.1.toNNReal,z.2) * (coefficient b γ k z.2 (read x z.1.toNNReal z.2)).toReal

def target (b : Scheme a) (γ : ℝ) (g : Test) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (x : E) (z : Plane) : ℝ :=
  g (z.1.toNNReal,z.2) * finalValue b γ z.2 (read x z.1.toNNReal z.2)

theorem part_meas (b : Scheme a) (γ : ℝ) (hg : Good g) (hr : Coords read) (k : ℕ) (x : E) :
    Measurable (part b γ g read k x) :=
  (hg.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul
    (clip_meas b γ k measurable_snd (hr.borel x))

omit [TopologicalSpace E] in
theorem pt_conv (b : Scheme a) (h : 0 < γ) (x : E) (z : Plane) :
    Tendsto (fun k => part b γ g read k x z) atTop (𝓝 (target b γ g read x z)) :=
  tendsto_const_nhds.mul (clip_limit b h _ _)

theorem target_meas (b : Scheme a) (h : 0 < γ) (hg : Good g) (hr : Coords read) (x : E) :
    Measurable (target b γ g read x) :=
  measurable_of_tendsto_metrizable (fun k => part_meas b γ hg hr k x)
    (tendsto_pi_nhds.mpr (pt_conv b h x))

def gap (a : ℝ) (T : ℝ≥0) (f g : Plane → ℝ) : ℝ≥0∞ :=
  eLpNorm (f-g) (ENNReal.ofReal a) (Clock.spaceTime T)

theorem gap_comm (a : ℝ) (T : ℝ≥0) (f g : Plane → ℝ) : gap a T f g = gap a T g f :=
  eLpNorm_sub_comm .. 

theorem gap_tri (ha : 1 ≤ a) (T : ℝ≥0) (f g h : Plane → ℝ) :
    gap a T f h ≤ gap a T f g + gap a T g h := by
  have he := eLpNorm_sub_le (μ:=Clock.spaceTime T) (f:=f-g) (g:=h-g)
    (ENNReal.one_le_ofReal.mpr ha)
  rw [sub_sub_sub_cancel_right, eLpNorm_sub_comm h g] at he
  exact he

theorem gap_eq (ha : 0 < a) {f h : Plane → ℝ} (hf : Measurable f) (hh : Measurable h) :
    gap a T f h = (∫⁻ z, ‖f z - h z‖ₑ^a ∂Clock.spaceTime T) ^ (1/a) := by
  rw [gap,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top (hf.sub hh).aestronglyMeasurable,ENNReal.toReal_ofReal ha.le]
  rfl

theorem power_le (hj : 1 ≤ γ * a) (hj' : γ * a ≤ 2) (x : ℝ≥0∞) :
    (x ^ γ)^a ≤ x + x^2 := by
  rw [← ENNReal.rpow_mul]
  rcases le_total x 1 with h|h
  · exact (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge h hj : x^(γ*a) ≤ x).trans
      (le_add_of_nonneg_right zero_le)
  · exact (by simpa only [ENNReal.rpow_two] using
      ENNReal.rpow_le_rpow_of_exponent_le h hj' : x^(γ*a) ≤ x^2).trans (le_add_of_nonneg_left zero_le)

theorem power_small {ι : Type*} {l : Filter ι} {v : ι → ℝ≥0∞}
    (ha : 0 < a) (h : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => (v i)^(1/a)) l (𝓝 0) := by
  have hh := (ENNReal.continuous_rpow_const (y:=1/a)).continuousAt.tendsto.comp h
  simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (one_div_pos.mpr ha)] using hh

theorem Coords.l1 (hr : Coords read) (x : E) (T : ℝ≥0) :
    Tendsto (fun u => ∫⁻ z, ‖realRead read u z - realRead read x z‖ₑ ∂Clock.spaceTime T)
      (𝓝 x) (𝓝 0) := by
  have hs := ENNReal.tendsto_ofReal (hr.continuous x _ T.val_nonneg)
  rw [ENNReal.ofReal_zero] at hs
  apply hs.congr'
  exact .of_forall fun u => ofReal_integral_norm_eq_lintegral_eNorm
    ((hr.integrable u _ T.val_nonneg).sub (hr.integrable x _ T.val_nonneg))

omit [TopologicalSpace E] in
theorem diff_clip (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 0 < a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) {M : ℝ} (hm : ∀ z, ‖g z‖ ≤ M)
    (k : ℕ) (x y : E) (z : Plane) :
    ‖part b γ g read k x z - part b γ g read k y z‖ₑ ^ a ≤
      ENNReal.ofReal M ^ a * (‖realRead read x z - realRead read y z‖ₑ +
        ‖realRead read x z - realRead read y z‖ₑ^2) := by
  rw [part,part,← mul_sub,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  apply mul_le_mul' (ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hm _)) ha.le)
  refine le_trans (ENNReal.rpow_le_rpow ?_ ha.le) (power_le hj hj' _)
  rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h.le]
  exact ENNReal.ofReal_le_ofReal (clip_sub b h h' _ _ _ _)

theorem clip_motion (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 0 < a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) (hg : Good g) (hr : Coords read) (x : E) (T : ℝ≥0)
    {ι : Type*} {l : Filter ι} {u : ι → E} (hu : Tendsto u l (𝓝 x)) (k : ι → ℕ) :
    Tendsto (fun i => gap a T (part b γ g read (k i) (u i)) (part b γ g read (k i) x))
      l (𝓝 0) := by
  obtain ⟨M,hM⟩ := hg.2
  have hM' : ENNReal.ofReal M ^ a ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg ha.le ENNReal.ofReal_ne_top).ne
  have hb := ENNReal.Tendsto.const_mul (((hr.l1 x T).comp hu).add ((hr.square x T).comp hu))
    (Or.inr hM')
  rw [add_zero,mul_zero] at hb
  simp only [gap_eq ha (part_meas b γ hg hr _ _) (part_meas b γ hg hr _ _)]
  apply power_small ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro i
  have h1 : Measurable (realRead read (u i)) := NNReal.continuous_coe.measurable.comp (hr.borel (u i))
  have h2 : Measurable (realRead read x) := NNReal.continuous_coe.measurable.comp (hr.borel x)
  refine (lintegral_mono (μ:=Clock.spaceTime T)
    (diff_clip (read:=read) b h h' ha hj hj' hM (k i) (u i) x)).trans ?_
  rw [lintegral_const_mul' _ _ hM',lintegral_add_left (f:=fun z => ‖realRead read (u i) z - realRead read x z‖ₑ) (h1.sub h2).eNorm]
  exact le_rfl

end SHEClosed.Actual.Limit

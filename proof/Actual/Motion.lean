import Actual.Coordinates
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
variable {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}
    {a γ : ℝ} {g : Test} {T : ℝ≥0}

theorem gap_dct (ha : 0 < a) {f : ℕ → Plane → ℝ} {u : Plane → ℝ}
    (hm : ∀ n, Measurable (f n)) (hu : Measurable u) (d : Plane → ℝ≥0∞)
    (hd : (∫⁻ z, d z ∂Clock.spaceTime T) ≠ ∞)
    (hb : ∀ n, ∀ᵐ z ∂Clock.spaceTime T, ‖f n z - u z‖ₑ^a ≤ d z)
    (hl : ∀ᵐ z ∂Clock.spaceTime T, Tendsto (fun n => f n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => gap a T (f n) u) atTop (𝓝 0) := by
  simp only [gap_eq ha (hm _) hu]
  apply power_small ha
  have hi := tendsto_lintegral_of_dominated_convergence (F:=fun n z => ‖f n z-u z‖ₑ^a)
    (f:=fun _ => 0) d (fun n => ((hm n).sub hu).eNorm.pow_const a) hb hd
  simp only [lintegral_zero] at hi
  apply hi
  filter_upwards [hl] with z hz
  have he := (ENNReal.continuous_rpow_const (y:=a)).continuousAt.tendsto.comp
    (hz.sub tendsto_const_nhds (b:=u z)).eNorm
  simpa only [Function.comp_def,sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos ha] using he

omit [TopologicalSpace E] in
theorem clip_bound (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1)
    {M : ℝ} (hm : ∀ z, ‖g z‖ ≤ M) (k : ℕ) (x : E) (z : Plane) :
    ‖part b γ g read k x z‖ₑ ≤ ENNReal.ofReal M * ‖realRead read x z‖ₑ^γ := by
  rw [part,eNorm_mul]
  apply mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hm _))
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,realRead,abs_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) h.le]
  exact ENNReal.ofReal_le_ofReal (clip_le b h h' _ _ _)

theorem at_fixed (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 0 < a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) (hg : Good g) (hr : Coords read) (x : E) (T : ℝ≥0) :
    Tendsto (fun k => gap a T (part b γ g read k x) (target b γ g read x)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hg.2
  have hm : Measurable (realRead read x) := NNReal.continuous_coe.measurable.comp (hr.borel x)
  have hfin : ((2 * ENNReal.ofReal M)^a) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ha.le (by finiteness)
  refine gap_dct ha (fun k => part_meas b γ hg hr k x) (target_meas b h hg hr x)
    (fun z => (2 * ENNReal.ofReal M)^a * (‖realRead read x z‖ₑ + ‖realRead read x z‖ₑ^2))
    ?_ ?_ (ae_of_all _ (pt_conv b h x))
  · rw [lintegral_const_mul' _ _ hfin.ne,lintegral_add_left hm.eNorm]
    exact (ENNReal.mul_lt_top hfin (ENNReal.add_lt_top.mpr
      ⟨(hr.integrable x _ T.val_nonneg).hasFiniteIntegral,hr.finite x T⟩)).ne
  · intro k
    filter_upwards with z
    have hu := clip_bound (read:=read) b h h' hM
    have ht := le_of_tendsto' (pt_conv (g:=g) (read:=read) b h x z).eNorm (fun n => hu n x z)
    have hb := eNorm_sub_le.trans (add_le_add (hu k x z) ht)
    rw [← two_mul,← mul_assoc] at hb
    refine (ENNReal.rpow_le_rpow hb ha.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    exact mul_le_mul' le_rfl (power_le hj hj' _)

theorem joint_motion (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 1 ≤ a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) (hg : Good g) (hr : Coords read) (x : E) (T : ℝ≥0)
    {ι : Type*} {l : Filter ι} {u : ι → E} (hu : Tendsto u l (𝓝 x))
    {k : ι → ℕ} (hk : Tendsto k l atTop) :
    Tendsto (fun i => gap a T (part b γ g read (k i) (u i)) (target b γ g read x)) l (𝓝 0) := by
  have h0 := zero_lt_one.trans_le ha
  have ht := (clip_motion b h h' h0 hj hj' hg hr x T hu k).add
    ((at_fixed b h h' h0 hj hj' hg hr x T).comp hk)
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    fun i => gap_tri ha T _ (part b γ g read (k i) x) _

/-- Closeness to a fixed moving comparison is open at any strict margin. -/
theorem gap_event {ι : Type*} {l : Filter ι} {u v : ι → Plane → ℝ} {f g : Plane → ℝ}
    (ha : 1 ≤ a) (hu : Tendsto (fun i => gap a T (u i) f) l (𝓝 0))
    (hv : Tendsto (fun i => gap a T (v i) g) l (𝓝 0))
    {δ : ℝ≥0∞} (hδ : gap a T f g < δ) :
    ∀ᶠ i in l, gap a T (u i) (v i) < δ := by
  have ht := hu.add ((tendsto_const_nhds (x:=gap a T f g)).add hv)
  rw [zero_add,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi
  refine lt_of_le_of_lt ((gap_tri ha T _ f _).trans (add_le_add le_rfl (gap_tri ha T _ g _))) ?_
  rw [gap_comm a T g (v i)]
  exact hi
end SHEClosed.Actual.Limit

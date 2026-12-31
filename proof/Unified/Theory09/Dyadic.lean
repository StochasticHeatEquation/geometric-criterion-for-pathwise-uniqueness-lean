import Unified.Theory09.Fubini

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

/-- Midpoint bisection. Both endpoints of each cell are kept. -/
def cells {E : Type*} [Add E] (H : ℝ → ℝ → E) : ℕ → ℝ → ℝ → E
  | 0, l, r => H l r
  | n+1, l, r => cells H n l ((l+r)/2) + cells H n ((l+r)/2) r

theorem cells_error {H : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {C δ : ℝ}
    {l r : ℝ} {n : ℕ} (hl : l ≤ r) (hδ : (r-l)*(1/2:ℝ)^n ≤ δ)
    (h : ∀ a b, l ≤ a → a ≤ b → b ≤ r → b-a ≤ δ →
      |H a b - (U b - U a)| ≤ C*(b-a)) :
    |cells H n l r - (U r - U l)| ≤ C*(r-l) := by
  induction n generalizing l r with
  | zero => exact h l r le_rfl hl le_rfl (by simpa using hδ)
  | succ n ih =>
    rw [pow_succ] at hδ
    let c := (l+r)/2
    have hlc : l ≤ c := by unfold c; linarith
    have hcr : c ≤ r := by unfold c; linarith
    have he : (c-l)*(1/2:ℝ)^n ≤ δ := by unfold c; linarith
    have hd : (r-c)*(1/2:ℝ)^n ≤ δ := by unfold c; linarith
    have ha := ih hlc he (fun a b x y z => h a b x y (z.trans hcr))
    have hb := ih hcr hd (fun a b x y z => h a b (hlc.trans x) y z)
    change |cells H n l c + cells H n c r - _| ≤ _
    rw [abs_le] at *
    constructor <;> linarith

theorem cells_bound {H : ℝ → ℝ → ℝ} {C : ℝ} {l r : ℝ} (n : ℕ) (hl : l ≤ r)
    (h : ∀ a b, l ≤ a → a ≤ b → b ≤ r → |H a b| ≤ C*(b-a)) :
    |cells H n l r| ≤ C*(r-l) := by
  simpa only [sub_zero] using cells_error (H := H) (U := fun _ => 0) (C := C) hl
    (le_refl ((r-l)*(1/2:ℝ)^n)) (fun a b x y z _ => by simpa using h a b x y z)

theorem cells_limit {H : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {C : ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : 0 ≤ C) (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ l r, 0 ≤ l → l ≤ r → r ≤ t → r-l ≤ δ →
        |H l r - (U r - U l)| ≤ C*ε*(r-l)) :
    Tendsto (fun n => cells H n 0 t) atTop (𝓝 (U t - U 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(C*t+1)
  have hp : 0 < C*t+1 := by positivity
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hb⟩ := h e he
  have hw : Tendsto (fun n : ℕ => (t-0)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (t-0)
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  refine (cells_error ht hn.le hb).trans_lt ?_
  have hx : e*(C*t+1) = ε := div_mul_cancel₀ _ hp.ne'
  linarith

def primitive (θ : ℝ) (b : ℝ → ℝ) (r : ℝ) := ∫ s in Ioc 0 (min r θ), b s

theorem primitive_diff {θ l r : ℝ} {b : ℝ → ℝ} (hθ : 0 ≤ θ) (hl : 0 ≤ l) (hr : l ≤ r)
    (hb : Continuous b) :
    primitive θ b r - primitive θ b l = ∫ s in Ioc (min l θ) (min r θ), b s := by
  have ha := le_min hl hθ
  have hd := min_le_min_right θ hr
  unfold primitive
  rw [← Ioc_union_Ioc_eq_Ioc ha hd, setIntegral_union (s := Ioc 0 (min l θ)) (t := Ioc (min l θ) (min r θ))
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc
    (hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self),add_sub_cancel_left]

theorem primitive_bound {θ l r C : ℝ} {b : ℝ → ℝ} (hθ : 0 ≤ θ) (hl : 0 ≤ l)
    (hr : l ≤ r) (hb : Continuous b) (hc : 0 ≤ C) (h : ∀ s ∈ Ioc 0 θ, |b s| ≤ C) :
    |primitive θ b r - primitive θ b l| ≤ C*(r-l) := by
  rw [primitive_diff hθ hl hr hb,← Real.norm_eq_abs]
  have hd := min_le_min_right θ hr
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact h s ⟨(le_min hl hθ).trans_lt hs.1,hs.2.trans (min_le_right ..)⟩
  · rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal
      (sub_nonneg.mpr hd)]
    apply mul_le_mul_of_nonneg_left _ hc
    rcases le_total l θ with he|he
    · rw [min_eq_left he]
      exact sub_le_sub (min_le_left ..) le_rfl
    · rw [min_eq_right he,min_eq_right (he.trans hr)]
      linarith

theorem cells_drift {θ t C : ℝ} {b Y : ℝ → ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ t)
    (hb : Continuous b) (hy : Continuous Y) (hc : 0 ≤ C) (h : ∀ s ∈ Ioc 0 θ, |b s| ≤ C) :
    Tendsto (fun n => cells (fun l r => (primitive θ b r - primitive θ b l) * Y r) n 0 t)
      atTop (𝓝 (∫ s in Ioc 0 θ, b s * Y s)) := by
  let U := primitive θ (fun s => b s * Y s)
  have he : U t - U 0 = ∫ s in Ioc 0 θ, b s * Y s := by
    simp [U,primitive,min_eq_right ht,min_eq_left hθ]
  rw [← he]
  apply cells_limit (hθ.trans ht) hc
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hy.continuousOn : ContinuousOn Y (Icc 0 t))) ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro l r hl hr hrt hd
  unfold U
  rw [primitive_diff hθ hl hr hb,primitive_diff (b := fun s => b s * Y s) hθ hl hr (hb.mul hy),
    ← integral_mul_const, ← integral_sub (f := fun s => b s * Y r) (g := fun s => b s * Y s)
      (((hb.mul (continuous_const (y := Y r))).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (((hb.mul hy).integrableOn_Icc).mono_set Ioc_subset_Icc_self),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C*ε) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsr := hs.2.trans (min_le_left ..)
    have hs0 := (le_min hl hθ).trans_lt hs.1
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,← dist_eq_norm]
    by_cases hx : l ≤ θ
    · have hls := (min_eq_left hx).symm.trans_lt hs.1
      exact mul_le_mul (h s ⟨hs0,hs.2.trans (min_le_right ..)⟩)
        (hu r ⟨hl.trans hr,hrt⟩ s ⟨hs0.le,hsr.trans hrt⟩
          (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsr)]; linarith)).le
        dist_nonneg hc
    · exact False.elim (hs.1.not_ge ((hs.2.trans (min_le_right ..)).trans
        (min_eq_right (le_of_not_ge hx)).symm.le))
  · rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal
      (sub_nonneg.mpr (min_le_min_right θ hr))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hε.le)
    rcases le_total l θ with he'|he'
    · rw [min_eq_left he']
      exact sub_le_sub (min_le_left ..) le_rfl
    · rw [min_eq_right he',min_eq_right (he'.trans hr)]
      linarith

end Unified.Theory09

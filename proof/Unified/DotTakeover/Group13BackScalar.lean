import Unified.DotTakeover.Group13BackPole

/- Convert the estimated real clock to conditional q bounds. A single
   scalar integral at each r works for every q, including q = 1. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

variable [IsProbabilityMeasure P] {K : ℝ≥0∞} {q : ℝ}

theorem envelopes (r : ℝ≥0) (F : Filtration ℝ≥0 m) (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∀ᵐ w ∂P, ∀ n : ℕ, 0 < n →
      P⁻[fun v => A v ^ p | F r] w ≤
      (n:ℝ≥0∞)^p + ((n:ℝ≥0∞)^p * (n:ℝ≥0∞)⁻¹) * P⁻[A | F r] w := by
  apply ae_all_iff.mpr
  intro n
  by_cases h : 0 < n
  · have hd : (n:ℝ≥0∞) ≠ 0 := by positivity
    have he : (n:ℝ≥0∞) ≠ ∞ := by finiteness
    let d := (n:ℝ≥0∞)^p
    let c := d * (n:ℝ≥0∞)⁻¹
    have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp he).ne
      (ENNReal.inv_ne_top.mpr hd)
    have h₁ : (fun v => A v ^ p) ≤ᵐ[P] (fun _ => d) + c • A :=
      ae_of_all P fun v => root_envelope hp hp' hd he (A v)
    have h₂ := condLExp_mono (mΩ := F r) h₁
    have h₃ := condLExp_add_left (mΩ := F r) (P := P) (X := fun _ => d)
      (c • A) measurable_const.aemeasurable
    have h₄ := condLExp_smul' (mΩ := F r) (P := P) A hc
    rw [condLExp_const (F.le r) P d] at h₃
    filter_upwards [h₂,h₃,h₄] with w hb hx hy _
    rw [hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul] at hb
    exact hb
  exact ae_of_all _ fun _ h' => (h h').elim


theorem finite_clock (hp : Paths.PredictableField F.predictable b)
    (hk : K ≠ ∞) (h : Budget P F X b a γ x r K) :
    ∀ᵐ w ∂P, clock a 0 1 (input r x b) w ≠ ∞ := by
  let A := clock a 0 1 (input r x b)
  have hm : Measurable A := (pole_pred (after_pred hp r) 1 x 1).clock a 0 1
  have hf : ∀ᵐ w ∂P, P⁻[A | F r] w ≠ ∞ := by
    unfold Budget at h
    filter_upwards [h] with w hw
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hk
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)) hw
  apply finite_from_levels hm (measurable_condLExp' (F r) P A) hf
  intro n
  exact setLIntegral_condLExp (F.le r) P A
    (measurableSet_le (measurable_condLExp (F r) P A) measurable_const)

theorem clock_q (hg : 0 ≤ γ) (hq : 1 ≤ q) (hqa : q < a) (h : Budget P F X b a γ x r K) :
    P⁻[fun z => clock a r 1 (input r x b) z ^ (q/a) | F r] ≤ᵐ[P] fun w =>
      ((1+K)*2) * (1 + ‖start X x r w‖ₑ^(q*γ)) := by
  have hq₀ := zero_lt_one.trans_le hq
  have ha := hq₀.trans hqa
  have hp := (div_pos hq₀ ha).le
  have he := envelopes r F P (clock a 0 1 (input r x b)) hp ((div_le_one ha).mpr hqa.le)
  have hm : (fun w => clock a r 1 (input r x b) w ^ (q/a)) ≤ᵐ[P]
      (fun w => clock a 0 1 (input r x b) w ^ (q/a)) :=
    ae_of_all P fun w => ENNReal.rpow_le_rpow (clock_le ..) hp
  unfold Budget datum at h
  filter_upwards [condLExp_mono (mΩ := F r) hm,h,he] with w hw hv hu
  have h₁ : 1 < a/q := (one_lt_div hq₀).mpr hqa
  have h₂ : 0 ≤ start X x r w := HeatStart.nonneg _ _ _
  have h₃ : a/q * (q*γ) = a*γ := by field_simp
  have h₄ : 1/(a/q) = q/a := by field_simp
  rw [← h₃] at hv
  rw [← h₄] at hu
  have h₅ := root_choose (α := a/q) (γ := q*γ) h₁ h₂ hv hu
  rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg h₂ _),ENNReal.ofReal_one,
    ← ENNReal.ofReal_rpow_of_nonneg h₂ (mul_nonneg hq₀.le hg)] at h₅
  rw [Real.eNorm_eq_ofReal h₂]
  rw [h₄] at h₅
  exact hw.trans h₅

def cost (a γ : ℝ) (C : ℝ → ℝ≥0∞) (q : ℝ) :=
  C q * ((1 + unitConst a γ (C (a*γ)))*2)

theorem cost_finite (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) {C : ℝ → ℝ≥0∞}
    (hC : ∀ t, C t ≠ ∞) (q : ℝ) : cost a γ C q ≠ ∞ := by
  obtain ⟨h,hj⟩ := exp_range ha hg
  exact ENNReal.mul_ne_top (hC q) (ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,unitConst_fin ha ha' hj h hg' (hC _)⟩)
    (by norm_num))

structure Scalar (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (a γ x : ℝ) (r : ℝ≥0) (C : ℝ → ℝ≥0∞) (N : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted F N
  cadlag : ∀ w, IsCadlag (fun s => N s w)
  zero : ∀ᵐ w ∂P, ∀ s ≤ r, N s w = 0
  read : ∀ s : ℝ≥0, r ≤ s → s < 1 → ∀ᵐ w ∂P, start X x s w - start X x r w = N s w
  bound : ∀ q, 1 ≤ q → q < a →
    P⁻[fun w => maximum r 1 N w ^ q | F r] ≤ᵐ[P]
      fun w => cost a γ C q * (1 + ‖start X x r w‖ₑ^(q*γ))

theorem scalar_estimate {N : ℝ≥0 → Ω → ℝ} {C : ℝ → ℝ≥0∞}
    (hg : 0 ≤ γ) (h : Budget P F X b a γ x r (unitConst a γ (C (a*γ))))
    (hq : 1 ≤ q) (hqa : q < a)
    (hm : ∀ G, MeasurableSet[F r] G →
      (∫⁻ w in G, maximum r 1 N w ^ q ∂P) ≤
        C q * ∫⁻ w in G, clock a r 1 (input r x b) w ^ (q/a) ∂P) :
    P⁻[fun w => maximum r 1 N w ^ q | F r] ≤ᵐ[P]
      fun w => cost a γ C q * (1 + ‖start X x r w‖ₑ^(q*γ)) := by
  have e := Group13.fromEvents (m := m) (P := P) (a := F r) (F.le r)
    (X := fun w => maximum r 1 N w ^ q)
    (Y := fun w => clock a r 1 (input r x b) w ^ (q/a)) (K := C q) hm
  filter_upwards [e,clock_q hg hq hqa h] with w he hh
  rw [cost,mul_assoc]
  exact he.trans (mul_le_mul_right hh _)

variable [F.IsComplete P] [F.IsRightContinuous]
    {Z : WhiteNoise P F} {δ : Index} {D : MarkedPRM δ P F}

theorem white_scalar {e : Scheme 2} (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput Z 1 μ X (amplitude e γ u))
    (mild : Theory15.MildRead (.white Z) μ X u (amplitude e γ u))
    (hg₀ : 1/2 ≤ γ) (hg' : γ < 1) (x : ℝ) (hr : r < 1) :
    ∃ N, Scalar P F X 2 γ x r gaussianConstant N := by
  have hb := white_clock data h mild hg₀ hg' x hr
  obtain ⟨hg,hj⟩ := exp_range (by norm_num : (1:ℝ)<2) hg₀
  have hf := finite_clock h.predictable
    (unitConst_fin (by norm_num) le_rfl hj hg hg' ENNReal.ofReal_ne_top) hb
  obtain ⟨ι,hι,⟨B⟩⟩ := Tail.basis_exists ℝ
  letI := hι.to_subtype
  have hp : Pred F (input r x (amplitude e γ u)) := pole_pred (after_pred h.predictable r) 1 x 1
  obtain ⟨N,j⟩ := walsh_exists B Z hp hf
  have hj' := white_cut (r := r) j (by
    intro t ht w y
    simp [input,pole,after,not_lt.mpr ht])
  refine ⟨N,j.1,fun w => (j.2.1 w).isCadlag,hj'.zero,
    fun _ hrs hs => white_read data h j hrs hs,?_⟩
  intro q hq hqa
  apply scalar_estimate hg hb hq hqa
  exact fun _ hG => hj'.gaussian_maximal_clock hG hq

theorem jump_scalar {e : Scheme δ.val} (data : Paths.WeakData P F δ.val μ X u)
    (h : Stable.RootInput D 1 μ X (amplitude e γ u))
    (mild : Theory15.MildRead (.marked D) μ X u (amplitude e γ u))
    (hg₀ : 1/δ.val ≤ γ) (hg' : γ < 1) (x : ℝ) (hr : r < 1) :
    ∃ N, Scalar P F X δ.val γ x r (poissonConstant δ) N := by
  have hb := jump_clock data h mild hg₀ hg' x hr
  obtain ⟨hg,hj⟩ := exp_range δ.property.1 hg₀
  have hf := finite_clock h.predictable
    (unitConst_fin δ.property.1 δ.property.2.le hj hg hg' ENNReal.ofReal_ne_top) hb
  obtain ⟨ι,hι,⟨B⟩⟩ := Tail.basis_exists ℝ
  letI := hι.to_subtype
  have hp := pole_pred (after_pred h.predictable r) 1 x 1
  obtain ⟨N,j⟩ := Tail.jump_exists B D hp MeasurableSet.univ hf
  have hj' := jump_cut (r := r) j (by
    intro t ht w y
    simp [input,pole,after,not_lt.mpr ht])
  refine ⟨N,j.1,j.2.1,hj'.zero,fun _ hrs hs => jump_read data h hf j hrs hs,?_⟩
  intro q hq hqa
  apply scalar_estimate hg hb hq hqa
  exact fun _ hG => hj'.moment hp MeasurableSet.univ hG hq hqa

end Group13.Back
#check Group13.Back.white_scalar
#check Group13.Back.jump_scalar
#print axioms Group13.Back.white_scalar
#print axioms Group13.Back.jump_scalar

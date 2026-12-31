import Unified.Laplace30.Compact

/-! short-laplace-proof. Uniformity is stated for an arbitrary uniformly
vanishing family of tests, without a compact support hypothesis. -/

open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Laplace30
open Unified.Local17.Physical
universe u

def smooth (v : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, heatKernel v (0-y) * f (x+y)

def UniformDecay (S : Set (ℝ → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ f ∈ S, ∀ x, R ≤ |x| → f x ≤ ε

def OrdinaryMean (P : Terminal) (v : ℝ) : Prop :=
  ∀ μ : State, ∀ f L, Test f L → Integrable (obs f) (P μ) ∧
    (∫ η, obs f η ∂P μ) = ∫ x, smooth v f x ∂μ.toMeasure

def Decreases (G : State → ℝ) : Prop :=
  ∀ μ ν : State, μ.toMeasure ≤ ν.toMeasure → G ν ≤ G μ

def ProductBound (G : State → ℝ) : Prop :=
  ∀ μ ν, G μ * G ν ≤ G (μ + ν)

theorem translate_decay {f : ℝ → ℝ} {B : ℝ} (h : UniformDecay {f}) :
    UniformDecay {g | ∃ b : ℝ, |b| ≤ B ∧ g = fun x => f (x-b)} := by
  intro ε hε
  obtain ⟨R,hR⟩ := h ε hε
  refine ⟨R+B,?_⟩
  rintro g ⟨b,hb,rfl⟩ x hx
  apply hR f (mem_singleton _) (x-b)
  have hh := abs_add_le (x-b) b
  rw [sub_add_cancel] at hh
  linarith

/-- A fixed change of space units and of test amplitude, with bounded
shifts made before the dilation. Positive dilation covers parabolic scaling. -/
theorem scaled_translate_decay {f : ℝ → ℝ} {L A c B : ℝ}
    (hf : Test f L) (h : UniformDecay {f}) (ha : 0 < A) (hc : 0 < c) :
    let S := {g | ∃ b : ℝ, |b| ≤ B ∧ g = fun x => A * f (c*(x-b))}
    (∀ g ∈ S, Test g (A*L)) ∧ UniformDecay S := by
  constructor
  · rintro g ⟨b,_,rfl⟩
    exact ⟨measurable_const.mul (hf.measurable.comp (by fun_prop)),
      fun x => mul_nonneg ha.le (hf.nonneg _),
      fun x => mul_le_mul_of_nonneg_left (hf.bound _) ha.le⟩
  intro ε hε
  obtain ⟨R,hR⟩ := h (ε / A) (div_pos hε ha)
  refine ⟨R/c + B,?_⟩
  rintro g ⟨b,hb,rfl⟩ x hx
  have h1 := abs_add_le (x-b) b
  rw [sub_add_cancel] at h1
  have h2 : R ≤ |c * (x-b)| := by
    rw [abs_mul,abs_of_pos hc,mul_comm,← div_le_iff₀ hc]
    linarith
  exact (mul_le_mul_of_nonneg_left (hR f (mem_singleton _) _ h2) ha.le).trans_eq
    (mul_div_cancel₀ _ ha.ne')

theorem smooth_decay {v L : ℝ} (hv : 0 < v) {S : Set (ℝ → ℝ)}
    (hS : ∀ f ∈ S, Test f L) (hdec : UniformDecay S) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ f ∈ S, ∀ x, R ≤ |x| → smooth v f x ≤ ε := by
  intro ε hε
  by_contra h
  push Not at h
  choose f hf x hx hbad using (fun n : ℕ => h n)
  have hp (n) := hS (f n) (hf n)
  have hg (y : ℝ) : Tendsto (fun n => f n (x n+y)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro d hd
    obtain ⟨R,hR⟩ := hdec (d/2) (half_pos hd)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (R+|y|))] with n hn
    have hxy' : |x n| ≤ |x n + y| + |y| := by
      simpa [sub_eq_add_neg] using abs_add_le (x n+y) (-y)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hp n).nonneg _)]
    exact (hR _ (hf n) _ (by linarith [hx n])).trans_lt (half_lt_self hd)
  have hint := integrable_heatKernel_sub hv 0
  have H : Tendsto (fun n => smooth v (f n) (x n)) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => heatKernel v (0-y) * L)
      (fun n => hint.aestronglyMeasurable.mul
        (((hp n).measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable))
      (hint.mul_const L) ?_ ?_
    · intro n
      filter_upwards with y
      have hy := (heatKernel_pos hv (0-y)).le
      rw [Real.norm_of_nonneg (mul_nonneg hy ((hp n).nonneg _))]
      exact mul_le_mul_of_nonneg_left ((hp n).bound _) hy
    · filter_upwards with y
      simpa only [mul_zero] using (hg y).const_mul (heatKernel v (0-y))
  rw [integral_zero] at H
  obtain ⟨n,hn⟩ := (H.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (hbad n).le) hn

theorem mass_restrict_le (μ : State) (K : Set ℝ) : mass (μ.restrict K) ≤ mass μ := by
  unfold mass
  rw [FiniteMeasure.restrict_measure_eq, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact measureReal_mono (subset_univ _)

theorem tail_value_loss {P : Terminal} {v L b : ℝ} {f : ℝ → ℝ}
    (hp : ∀ μ, IsProbabilityMeasure (P μ)) (hm : OrdinaryMean P v)
    (hf : Test f L) (hb : 0 ≤ b) (μ : State) (K : Set ℝ) (hk : MeasurableSet K)
    (ht : ∀ x ∉ K, smooth v f x ≤ b) :
    1 - value P f (μ.restrict Kᶜ) ≤ b * mass μ := by
  let ν := μ.restrict Kᶜ
  letI := hp ν
  obtain ⟨hi,he⟩ := hm ν f L hf
  refine (hf.loss_le_mean P ν hi).trans (he.le.trans ?_)
  by_cases hint : Integrable (smooth v f) ν.toMeasure
  · have hle : smooth v f ≤ᵐ[ν.toMeasure] (fun _ => b) := by
      filter_upwards [ae_restrict_mem (μ := μ.toMeasure) hk.compl] with x hx using ht x hx
    refine (integral_mono_ae hint (integrable_const _) hle).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (mass_restrict_le μ Kᶜ) hb
  · rw [integral_undef hint]
    exact mul_nonneg hb (mass_nonneg _)

theorem short_laplace {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : ℝ), 0 < v →
      ∀ (P : ℕ → Terminal), (∀ n μ, IsProbabilityMeasure (P n μ)) →
      PowerLimit.{u} P α γ v → (∀ n, OrdinaryMean (P n) v) →
      ∀ (S : Set (ℝ → ℝ)) (L : ℝ), (∀ f ∈ S, Test f L) → UniformDecay S →
      (∀ n f, f ∈ S → Decreases (value (P n) f) ∧ ProductBound (value (P n) f)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f ∈ S, ∀ μ ν,
        0 ≤ delta (P n) f μ ν ∧ delta (P n) f μ ν ≤ value (P n) f μ *
          (C * v ^ (-(powerIndex α γ + 1/2)) * mass ν + ε) := by
  obtain ⟨C,hC,H⟩ := compact_laplace_loss.{u} ha hg
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro v hv P hp hlim hm S L hS hdec horder ε hε
  let a := powerIndex α γ + 1/2
  let b := ε / 2 / v^a
  have hpos : 0 < v^a := by positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨R,hR⟩ := smooth_decay hv hS hdec b hb
  let K := Icc (-R) R
  filter_upwards [H v hv P hp hlim K isCompact_Icc L (ε/2) (half_pos hε)]
    with n hn f hf μ ν
  obtain ⟨hd,hmul⟩ := horder n f hf
  have htest := hS f hf
  have hnonneg := value_nn (P n) f μ
  have hsmall : 1 - value (P n) f ν ≤ max 1 C * v^(-a) * mass ν + ε := by
    by_cases hν : mass ν ≤ v^a
    · have hk : (ν.restrict K) Kᶜ = 0 := by
        rw [FiniteMeasure.restrict_apply _ _ measurableSet_Icc.compl]
        simp [K]
      have hi := hn (ν.restrict K) hk ((mass_restrict_le ν K).trans hν) f htest
      have ht := tail_value_loss (hp n) (hm n) htest hb.le ν K measurableSet_Icc
        (fun x hx => hR f hf x (le_of_not_ge fun h => hx (abs_le.mp h)))
      have he : ν.restrict K + ν.restrict Kᶜ = ν := by
        apply Subtype.ext
        exact Measure.restrict_add_restrict_compl measurableSet_Icc
      have hsum := hmul (ν.restrict K) (ν.restrict Kᶜ)
      rw [he] at hsum
      letI := hp n (ν.restrict K)
      letI := hp n (ν.restrict Kᶜ)
      have hprod := mul_nonneg (sub_nonneg.mpr (htest.value_le (P n) (ν.restrict K)))
        (sub_nonneg.mpr (htest.value_le (P n) (ν.restrict Kᶜ)))
      have hcost : C * v^(-a) * mass (ν.restrict K) ≤ max 1 C * v^(-a) * mass ν :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (mass_restrict_le ν K) (mass_nonneg _) (by positivity)
      have htail : b * mass ν ≤ ε/2 :=
        (mul_le_mul_of_nonneg_left hν hb.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
      change 1 - value (P n) f (ν.restrict K) ≤ C * v^(-a) * mass (ν.restrict K) + ε/2 at hi
      linarith
    · have hlarge : 1 ≤ v^(-a) * mass ν := by
        rw [Real.rpow_neg hv.le, inv_mul_eq_div]
        exact (one_le_div hpos).mpr (le_of_not_ge hν)
      rw [mul_assoc]
      have h1 := one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) C) hlarge
      linarith [value_nn (P n) f ν]
  refine ⟨sub_nonneg.mpr (hd μ (μ+ν) ?_),?_⟩
  · rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  · unfold delta
    refine (sub_le_sub_left (hmul μ ν) (value (P n) f μ)).trans ?_
    rw [← mul_one_sub]
    exact mul_le_mul_of_nonneg_left hsmall hnonneg

end Unified.Laplace30

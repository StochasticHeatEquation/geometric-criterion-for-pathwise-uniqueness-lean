import Unified.Local18.SiteTest

/-! Realize the two inequalities on the good set by an ordinary
finite-test neighbourhood of one nonzero atomic target. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def nearTest (π : FM) (g : ℝ → ℝ) (e : ℝ) : Set FM :=
  {η | |Gaussian.pair η g - Gaussian.pair π g| < e ∧ |moment η 128 - moment π 128| < e}

def originAtom : FM := ⟨Measure.dirac (0 : ℝ), inferInstance⟩

def atomicTarget (m : ℝ) : FM :=
  (m / heatKernel 128 0).toNNReal • originAtom

theorem atomic_test {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) (hg : g 0 = heatKernel 128 0) :
    Gaussian.pair (atomicTarget m) g = m := by
  have hp := heatKernel_pos (by norm_num : (0:ℝ) < 128) 0
  rw [Gaussian.pair, atomicTarget, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]
  change ((m / heatKernel 128 0).toNNReal : ℝ) * (∫ x, g x ∂Measure.dirac (0 : ℝ)) = m
  rw [Real.coe_toNNReal _ (div_pos hm hp).le, integral_dirac, hg, div_mul_cancel₀ _ hp.ne']

theorem atomic_near_subset {M δ : ℝ} (hm : 0 < M) (hd : 0 < δ) :
    nearTest (atomicTarget (M+δ/2)) siteTest (δ/2) ⊆ target M δ := by
  let m := M + δ/2
  have pm : 0 < m := by unfold m; positivity
  have t := atomic_test pm siteTest siteTest_zero
  have s : moment (atomicTarget m) 128 = m := atomic_test pm (heatKernel 128) rfl
  intro η h
  obtain ⟨a,b⟩ := h
  rw [t] at a
  rw [s] at b
  change |siteValue η - m| < δ/2 at a
  exact ⟨by unfold m at a; linarith [(abs_lt.mp a).1],
    by unfold m at b; linarith [(abs_lt.mp b).2]⟩

theorem target_neighbourhood {M δ : ℝ} (hm : 0 < M) (hd : 0 < δ) :
    ∃ π : FM, π ≠ 0 ∧ nearTest π siteTest (δ/2) ⊆ target M δ := by
  have pm : 0 < M+δ/2 := by positivity
  have s : moment (atomicTarget (M+δ/2)) 128 = M+δ/2 := atomic_test pm (heatKernel 128) rfl
  refine ⟨_, ?_, atomic_near_subset hm hd⟩
  intro h
  rw [h] at s
  simp [moment] at s
  exact pm.ne s

/-- The m = 1 argument uses only one smooth compact test in addition
to p₁₂₈. The access probability may depend on the box, target and lag. -/
def oneTestAccess (P : FM → Measure FM) (L : ℝ) : Prop :=
  (box L).Nonempty → ∀ π : FM, π ≠ 0 → ∀ g : ℝ → ℝ, Gaussian.IsTest g →
    ∀ e : ℝ, 0 < e → ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box L, p ≤ (P μ).real (nearTest π g e)

theorem target_access {P : FM → Measure FM} {L M δ : ℝ} (hm : 0 < M) (hd : 0 < δ)
    (prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ)) (access : oneTestAccess P L) :
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box L, p ≤ (P μ).real (target M δ) := by
  rcases (box L).eq_empty_or_nonempty with he | ne
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨π,np,sub⟩ := target_neighbourhood hm hd
  obtain ⟨p,hp,h⟩ := access ne π np siteTest siteTest_smooth _ (half_pos hd)
  refine ⟨p,hp,fun μ hμ => ?_⟩
  have := prob μ hμ
  exact (h μ hμ).trans (measureReal_mono sub)

theorem compact_oneTestAccess {P : FM → Measure FM} {L : ℝ}
    {S : Type*} [TopologicalSpace S] {C : Set S} (hc : IsCompact C)
    (access : (box L).Nonempty → ∀ π : FM, π ≠ 0 → ∀ g : ℝ → ℝ, Gaussian.IsTest g →
      ∀ e : ℝ, 0 < e → ∃ f : S → ℝ, LowerSemicontinuousOn f C ∧
        (∀ s ∈ C, 0 < f s) ∧
        ∀ μ ∈ box L, ∃ s ∈ C, f s ≤ (P μ).real (nearTest π g e)) : oneTestAccess P L := by
  intro ne π hp g hg e he
  obtain ⟨f,hf,hpos,hr⟩ := access ne π hp g hg e he
  exact compact_access hc hf hpos hr

end Unified.Local18

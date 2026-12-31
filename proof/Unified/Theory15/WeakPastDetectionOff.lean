import Unified.Theory15.WeakPastDetectionWide
import Unified.Theory15.WeakPastDetectionStrict

/-! A single small dyadic scale for the drift and for the strict
exponent. It can be chosen independently of a witness extraction scale.
The only given spectral data are the function, bounds and eigenrelation. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open SHEUnified.Group10Drift
universe v
variable {K : Law} {α γ b k ρ : ℝ} {Φ : FM → ℝ}

theorem boundary_weight_identity (ν : FM) : W 128 (1/4) 8 ν = wide ν := rfl

theorem actual_boundary_dyadic_off (actual : actualLaw.{v} K α γ) :
    ∃ b ∈ Ioc (0:ℝ) (1/1024), (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) ∧
    ∃ L : ℝ, 0 < L ∧ ∀ ν : FM, ¬ CriticalGeometry.hitBox L ν →
      readQ K focus (powerIndex α γ) b wide ν ≤ b * Real.sqrt b * wide ν := by
  obtain ⟨⟨t,ht,steps⟩,_⟩ := actual_for_width actual (le_refl (128:ℝ))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (lt_min ht.1 (by norm_num : (0:ℝ) < 1/1024)) (by norm_num : (1/2:ℝ) < 1)
  have hn' : 1 ≤ n := by
    by_contra! small
    have e : n = 0 := by omega
    rw [e,pow_zero] at hn
    exact (not_lt.mpr ht.2.le) (hn.trans_le (min_le_left _ _))
  let b := (1/2:ℝ)^n
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨L,C,hl,_,uniform⟩ := steps b ⟨bp,hn.le.trans (min_le_left _ _)⟩
  have off := (uniform (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨by norm_num,by norm_num⟩).2.2
  refine ⟨b,⟨bp,hn.le.trans (min_le_right _ _)⟩,⟨n,hn',rfl⟩,L,hl,?_⟩
  intro ν out
  have hnreg : ν ∉ region L := out
  have h := off ν
  rw [indicator_of_notMem hnreg,add_zero,
    show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add bp,Real.rpow_one,← Real.sqrt_eq_rpow] at h
  have mw : Measurable wide := boundary_weight_measurable (by norm_num : (0:ℝ) < 128) (1/4) 8
  rw [← full_read mw]
  exact h

theorem boundary_strict_of_given_eigenfunction (actual : actualLaw.{v} K α γ)
    (hp : ρ ∈ Icc (0:ℝ) (1/2))
    (mf : Measurable Φ) (dom : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (low : positiveBoxes Φ)
    (eig : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus (powerIndex α γ) s Φ μ = s^ρ * Φ μ) :
    ρ < 1/2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus (powerIndex α γ) s wide μ ≤ C * s^ρ * wide μ := by
  obtain ⟨A,ha,upper⟩ := actual_boundary_wide_transfer actual hp mf dom low eig (le_refl (128:ℝ))
  have main (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (ν : FM) :
      readQ K focus (powerIndex α γ) s wide ν ≤ (2*A) * s^ρ * wide ν := by
    have h := upper (1/4) ⟨by norm_num,by norm_num⟩ 8 ⟨by norm_num,by norm_num⟩ s hs ν
    change readQ K focus (powerIndex α γ) s wide ν ≤ A*s^ρ*(wide ν+wide ν) at h
    exact h.trans_eq (by ring)
  have hc : 0 ≤ 2*A := by positivity
  obtain ⟨b,hb,_,L,hl,off⟩ := actual_boundary_dyadic_off actual
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have dr (ν : State) (hn : ν ∉ box Y Z L) :
      act (transition K (powerIndex α γ) b) V ν ≤ b^(3/2:ℝ)*V ν := by
    have h := off ν.val (fun h => hn ⟨h.2,h.1⟩)
    rw [← restore_V,read_act (f:=V) (measurable_weight my mz (1/4) 8),restoreZero_val,
      Real.sqrt_eq_rpow] at h
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb.1,Real.rpow_one]
    exact h
  have range : b^ρ ∈ Icc (Real.sqrt b) 1 := by
    rw [Real.sqrt_eq_rpow]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge hb.1 bi.2.le hp.2,
      Real.rpow_le_one hb.1.le bi.2.le hp.1⟩
  have strict := boundary_strict_radius_of_growth actual bi hl range hc dr
    (boundary_growth_from_main actual bi main)
  refine ⟨lt_of_le_of_ne hp.2 ?_,2*A,hc,main⟩
  intro he
  rw [he,← Real.sqrt_eq_rpow] at strict
  exact lt_irrefl _ strict

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_weight_identity
#print axioms Unified.Local17.Physical.boundary_weight_identity
#check @Unified.Local17.Physical.actual_boundary_dyadic_off
#print axioms Unified.Local17.Physical.actual_boundary_dyadic_off
#check @Unified.Local17.Physical.boundary_strict_of_given_eigenfunction
#print axioms Unified.Local17.Physical.boundary_strict_of_given_eigenfunction

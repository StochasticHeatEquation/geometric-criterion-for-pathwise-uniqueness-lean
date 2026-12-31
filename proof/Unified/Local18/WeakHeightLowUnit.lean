import Unified.Local18.WeakHeightLowScalar
import Unified.Local17.KernelScale
import Unified.Local18.Absorbing

/-! Uniform capped-height probability for the actual unit state kernel,
using the terminal bridge-descent theorem and regularity of its actual law. -/
open Filter Set MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18
open Unified.Local17.Physical

universe v
local notation "FM" => FiniteMeasure ℝ
variable {K : Law} {α γ C k H : ℝ}

theorem unit_kernel_regular (actual : actualLaw.{v} K α γ) (μ : FM) :
    ∀ᵐ η ∂K 1 μ, η ∈ Shift.regularMeasures := by
  obtain ⟨Ω,m,p,F,X,u,prob,path,law,_⟩ := (actual_states actual).1 μ
  letI : IsProbabilityMeasure p := prob
  obtain ⟨f,_,hf⟩ := path.fixed 1 (by norm_num)
  rw [← law 1]
  exact (ae_map_iff path.adapted.measurable.aemeasurable Shift.measurable_regularMeasures).mpr
    (hf.mono fun w hw => ⟨f w,hw⟩)

theorem actual_unit_cap (actual : actualLaw.{v} K α γ)
    (ha : 1 < α) (hg : 0 ≤ γ) (hg' : γ < 1)
    (hk : 0 ≤ k) (hc : 0 ≤ C) (hH : 0 ≤ H)
    (bands : ∀ ν : FM, ν ≠ 0 → bandAt (K 1 ν) ν k 0 γ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ν : FM) (m d : ℝ),
      0 ≤ m → d ∈ Icc (400:ℝ) 401 →
      HeatStart.evolve ν 1 0 = d^(-k)*m →
      (K 1 ν).real {η | (readProfile η 0 : ℝ) ≤ d^(-k)*H} ≤ A*(1+m)^(-10*α) := by
  letI : IsMarkovKernel (K 1) := atStart.markov (actual_states actual).1 1
  obtain ⟨A,hA,h⟩ := scaled_cap_probability_bound ha hg' hk hc hH
  refine ⟨A,hA,?_⟩
  intro ν m d hm hd he
  apply h m d _ hm hd measureReal_le_one
  intro hm'
  have pd : 0 < d := by linarith [hd.1]
  have pf : 0 < d^(-k) := Real.rpow_pos_of_pos pd _
  have nz : ν ≠ 0 := by
    intro e
    rw [e, show HeatStart.evolve (0 : FM) 1 0 = 0 by
      unfold HeatStart.evolve; simp] at he
    have hpos : 0 < d^(-k)*m := mul_pos pf (by linarith)
    linarith
  have hsub : {η : FM | (readProfile η 0 : ℝ) ≤ d^(-k)*H} ⊆
      {η : FM | (readProfile η 0 : ℝ) < HeatStart.evolve ν 1 0 / 2} := by
    intro η hη
    change (readProfile η 0 : ℝ) ≤ d^(-k)*H at hη
    change (readProfile η 0 : ℝ) < HeatStart.evolve ν 1 0 / 2
    rw [he]
    nlinarith only [hη, mul_lt_mul_of_pos_left hm' pf]
  refine (measureReal_mono hsub).trans ?_
  rw [← he]
  exact descent_of_bands hc hg hg' (unit_kernel_regular actual ν) (bands ν nz)

end Unified.Local18
#print axioms Unified.Local18.actual_unit_cap

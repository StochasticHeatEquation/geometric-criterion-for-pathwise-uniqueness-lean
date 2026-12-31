import Unified.Local16.FreeFailure

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}
variable {U : ℝ → Ω → ℝ≥0} {a c D E : ℝ}

variable {n : ℕ} {ψ : Fin n → ℝ → ℝ} {d : Fin n → ℝ}

def freeTarget (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (B : ℝ) : Set (FiniteMeasure ℝ) :=
  {ξ | (∀ i, 2*d i ≤ pair ξ (ψ i)) ∧ pair ξ (heatKernel 32) ≤ B}

def freeCap (D M : ℝ) := 4 * (freeHigh 0 * D * M)

theorem free_mass_fail (h : FreeDensity P X μ T k γ q C U)
    (ht : (T:ℝ) ∈ Icc (1/2:ℝ) 1) (hD : 0 < D) (hM : 0 < M)
    (hm : pair μ (heatKernel 64) ≤ D*M) :
    P.real {w | freeCap D M < pair (X T w) (heatKernel 32)} ≤ 1/4 := by
  let Y := fun w => pair (X T w) (heatKernel 32)
  have hn : 0 ≤ᵐ[P] Y := ae_of_all _ fun w => integral_nonneg (heatKernel_nonneg _)
  obtain ⟨hi,he⟩ := h.mass32 ht hm
  have hh := mul_meas_ge_le_integral_of_nonneg hn hi (freeCap D M)
  have hp : 0 < freeCap D M := by have := freeHigh_pos 0; unfold freeCap; positivity
  have hs : {w | freeCap D M < Y w} ⊆ {w | freeCap D M ≤ Y w} :=
    fun w hw => (show freeCap D M < Y w from hw).le
  refine (measureReal_mono hs).trans (le_of_mul_le_mul_left ?_ hp)
  exact hh.trans (he.trans_eq (by unfold freeCap; ring))

def failureShare (n : ℕ) : ℝ := 1 / (4 * (n+1:ℝ))

theorem free_union (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ)
    (h : ∀ i, P.real {w | pair (X T w) (ψ i) < 2*d i} ≤ failureShare n)
    (hb : P.real {w | b < pair (X T w) (heatKernel 32)} ≤ 1/4) :
    1/2 ≤ P.real {w | X T w ∈ freeTarget ψ d b} := by
  let E := fun i => {w | pair (X T w) (ψ i) < 2*d i}
  let B := {w | b < pair (X T w) (heatKernel 32)}
  let A := {w | X T w ∈ freeTarget ψ d b}
  have he : P.real (⋃ i, E i) ≤ 1/4 := by
    refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,failureShare]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hu : univ ⊆ A ∪ ((⋃ i, E i) ∪ B) := by
    intro w _
    by_cases hw : ∀ i, 2*d i ≤ pair (X T w) (ψ i)
    · rcases le_or_gt (pair (X T w) (heatKernel 32)) b with hm|hm
      · exact Or.inl ⟨hw,hm⟩
      · exact Or.inr (Or.inr hm)
    · push Not at hw
      obtain ⟨i,hi⟩ := hw
      exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i,hi⟩))
  have hx := (measureReal_mono (μ := P) hu).trans (measureReal_union_le A _)
  rw [probReal_univ] at hx
  have hy := (measureReal_union_le (μ := P) (⋃ i, E i) B).trans (add_le_add he hb)
  change 1/2 ≤ P.real A
  linarith

universe v
/-- For each sufficiently large M the second threshold is fixed before choosing
the initial measure, solution, or time. The event concerns one time at a time. -/
theorem free_segment (hf : ∀ i, Bright (ψ i)) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D)
    (hk : 0 ≤ k) (hγ : 0 ≤ γ ∧ γ < 1) (hq : 1 < q) (C : ℝ) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap D M ∧
      ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {U : ℝ → Ω → ℝ≥0},
      (T:ℝ) ∈ Icc (1/2:ℝ) 1 → c*M ≤ pair μ g → pair μ (heatKernel 64) ≤ D*M →
      FreeDensity P X μ T k γ q C U → 1/2 ≤ P.real {w | X T w ∈ freeTarget ψ d (freeCap D M)} := by
  have ha := eventually_all.mpr (fun i => free_test_failure.{v} (hf i) hg hc hD hk hγ hq C
    (d i) (by unfold failureShare; positivity : 0 < failureShare n))
  filter_upwards [ha,eventually_gt_atTop (0:ℝ)] with M h hM
  refine ⟨hM,by have := freeHigh_pos 0; unfold freeCap; positivity,?_⟩
  intro Ω m P hP μ X T U ht hm hu hd
  exact free_union ψ d (fun i => h i ht hm hu hd) (free_mass_fail hd ht hD hM hu)

end Unified.Local16.Control

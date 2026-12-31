import Unified.Laplace30.GridOrigins
import Unified.Laplace30.FirstChord
import Unified.Laplace30.WindowChord
import Unified.Laplace30.ReaderCoarse

/-! Exact B106 prices for the ordinary reader with arbitrary driver
and arbitrary exhaustion filter. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 1550000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {f : Strong.Reader E}
    {α γ R η H ε : ℝ}


theorem reader_grid_short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (grid : VanishingGrid.{u} α γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [MeasurableSpace E]
      (l : Filter (Strong.Fixed α)) (P : Strong.Fixed α → Measure E)
      (F : Strong.Fixed α → Strong.Reader E),
      (∀ ξ : ℝ, 0 < ξ → ∀ M : ℝ, ∀ᶠ b in l, b.ξ ≤ ξ ∧ Icc (-M) M ⊆ b.A) →
      (∀ b, Measurable (F b)) →
      (∀ b s, SchemeTerminal.{u} (ofFixed b) γ s (readLaw (P b) (F b) s)) →
      ∀ R η H ε : ℝ, 0 < η → 0 < H → 0 ≤ ε →
      ∀ s : ℝ≥0, 0 < s → ∀ δ : ℝ, 0 < δ → ∀ᶠ b in l,
      ∀ x y : State, x.toMeasure ≤ y.toMeasure →
        fullPrice (P b) (F b) s R η H ε x - fullPrice (P b) (F b) s R η H ε y ≤
          fullPrice (P b) (F b) s R η H ε x *
            (C * (s:ℝ)^(-(powerIndex α γ + 1/2)) *
              (y.toMeasure.real univ - x.toMeasure.real univ) + δ) := by
  obtain ⟨C,hC,Hs⟩ := short_grid_kernel ha hg grid
  refine ⟨C,hC,?_⟩
  intro E m l P F small mf hs R η H ε hη hH he s ht δ hd
  let g := perturbed R η H ε
  have htest : ∀ h ∈ ({g} : Set (ℝ → ℝ)), Test h (cap η H ε) := by
    intro h hh
    rw [show h = g from hh]
    exact perturbed_test hη hH he R
  obtain ⟨ξ,M,hξ,_,h⟩ := Hs s ht {g} _ htest (perturbed_decay hH he R η) δ hd
  filter_upwards [small ξ hξ M] with b hb
  intro x y hxy
  have eq : x + variationState y x = y := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add,add_comm]
    exact (ordered_sum hxy).symm
  have cost := (h (ofFixed b) hb.1 hb.2 _ (hs b s) g (mem_singleton _)
    x (variationState y x)).2
  unfold delta g at cost
  rw [eq,←mass_gap hxy,full_price_eq (mf b) s hη hH he,
    full_price_eq (mf b) s hη hH he] at cost
  exact cost

theorem reader_raw_lower {C₀ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) :
    let e := 2/(α-α*γ)
    ∃ U : ℝ, 0 < U ∧ ∀ (b : Strong.Fixed α) (t : ℝ≥0), 1 ≤ t → t ≤ 2 →
      ∀ (E : Type) [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E),
      Measurable f → SchemeTerminal.{u} (ofFixed b) γ t (readLaw ρ f t) →
      RawIto.{u} (ofFixed b) γ t →
      ∀ R η : ℝ, 2 ≤ R → 0 < η → η ≤ 1 → b.ξ ≤ η →
      Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ b.A →
      ∀ μ : State, (∫ x, heatKernel H x ∂μ.toMeasure) ≤ C₀ →
        exp (-(U*(1+R+exp (R^2/H)))) ≤ windowPrice ρ f t (Metric.ball 0 R) η μ := by
  obtain ⟨U,hU,h⟩ := coarse_lower_raw.{u} ha hg hH hC₀
  refine ⟨U,hU,?_⟩
  intro b t ht ht' E m ρ f mf hs hi R η hR hη hη' hξ hA μ hm
  rw [←window_price_eq mf t hη measurableSet_ball]
  exact h (ofFixed b) t (by exact_mod_cast ht) (by exact_mod_cast ht') _ hs hi
    μ hm R η hR hη hη' hξ hA


theorem reader_first_visit {C₂ c C : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C) :
    ∃ k : ℝ, 0 < k ∧ ∀ (B : Strong.Fixed α) (E : Type) [MeasurableSpace E]
      (ρ : Measure E) (f : Strong.Reader E), Measurable f →
      SchemeTerminal.{u} (ofFixed B) γ 1 (readLaw ρ f 1) →
      BridgeHalf.{u} (ofFixed B) γ 1 c C →
      ∀ μ ν : State, (∫ y, heatKernel (2*H+4) y ∂μ.toMeasure) ≤ C₂ →
      ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → mass ν ≤ 1 →
      ∀ ε : ℝ, ε ∈ Icc 0 1 → StartConvex (fullPrice ρ f 1 1 1 H ε) →
      k * mass ν ≤ fullPrice ρ f 1 1 1 H ε μ - fullPrice ρ f 1 1 1 H ε (μ+ν) := by
  obtain ⟨k,hk,h⟩ := first_visit_convex.{u} (C₂ := C₂) ha hg hH hc hC
  refine ⟨k,hk,?_⟩
  intro B E m ρ f mf hs hd μ ν hμ hν hz ε hε hconv
  have heq : value (readLaw ρ f 1) (modified H ε) = fullPrice ρ f 1 1 1 H ε :=
    funext (full_price_eq mf 1 zero_lt_one (show 0 < H by linarith) hε.1 1)
  rw [←heq] at hconv ⊢
  exact h (ofFixed B) _ hs hd μ ν hμ hν hz ε hε hconv

end Unified.Laplace30.Coarse

import Unified.Laplace30.ReaderActual
import Unified.Laplace30.ShortKernel

/-! Direct short output on B106 readers. The arbitrary exhaustion
filter can be instantiated by regularLimit and regular_small. -/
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

def fullPrice (ρ : Measure E) (f : Strong.Reader E) (s : ℝ≥0) (R η H ε : ℝ) (x : State) :=
  ∫ w, exp (-fullObservation R η H ε ((f (x,w)).val s)) ∂ρ

def windowPrice (ρ : Measure E) (f : Strong.Reader E) (s : ℝ≥0) (J : Set ℝ) (η : ℝ)
    (x : State) :=
  ∫ w, exp (-(((f (x,w)).val s).toMeasure.real J / η)) ∂ρ

theorem full_price_eq (mf : Measurable f) (s : ℝ≥0)
    (hη : 0 < η) (hH : 0 < H) (he : 0 ≤ ε) (R : ℝ) (x : State) :
    value (readLaw ρ f s) (perturbed R η H ε) x = fullPrice ρ f s R η H ε x := by
  rw [read_value mf s (perturbed_test hη hH he R)]
  simp_rw [perturbed_obs hη hH]
  rfl

theorem window_price_eq (mf : Measurable f) (s : ℝ≥0)
    (hη : 0 < η) {J : Set ℝ} (mj : MeasurableSet J) (x : State) :
    value (readLaw ρ f s) (windowTest J η) x = windowPrice ρ f s J η x := by
  rw [read_value mf s (window_test mj hη)]
  simp_rw [window_obs mj]
  rfl

theorem reader_short (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (mesh : Passage22.{u} ha hg) :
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
  obtain ⟨C,hC,Hs⟩ := short_laplace_kernel ha hg mesh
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

end Unified.Laplace30.Coarse

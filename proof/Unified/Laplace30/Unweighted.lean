import Unified.Laplace30.Grange

/-! Fubini and the reverse-time integrating factor, applied only to
the ordinary, unweighted stopped Itô decomposition. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b A : ℝ} {g z : ℝ → Ω → ℝ}

structure OrdinaryDecomposition (P : Measure Ω) (a b A : ℝ) (z g : ℝ → Ω → ℝ) : Prop where
  drift : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc a b)).prod P)
  state : ∀ s ∈ Icc a b, Integrable (z s) P
  identity : ∀ s ∈ Icc a b, ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
    ∀ᵐ ω ∂P, z s ω = A + M ω + ∫ t in Ioc s b, g t ω

theorem OrdinaryDecomposition.mean (h : OrdinaryDecomposition P a b A z g)
    {s : ℝ} (hs : s ∈ Icc a b) :
    (∫ ω, z s ω ∂P) = A + ∫ t in Ioc s b, ∫ ω, g t ω ∂P := by
  have hsub : Ioc s b ⊆ Ioc a b := fun _ ht => ⟨hs.1.trans_lt ht.1,ht.2⟩
  have hi : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc s b)).prod P) :=
    h.drift.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  obtain ⟨M,im,em,eq⟩ := h.identity s hs
  have hj : Integrable (fun ω => ∫ t in Ioc s b, g t ω) P := hi.integral_prod_right
  have ii : Integrable (fun ω => A + M ω) P := (integrable_const A).add im
  rw [integral_congr_ae eq, integral_add ii hj,
    integral_add (integrable_const A) im,em,integral_integral_swap hi]
  simp

theorem OrdinaryDecomposition.terminal (h : OrdinaryDecomposition P a b A z g)
    (hab : a ≤ b) {B q : ℝ → ℝ} (cB : ContDiffOn ℝ 1 B (Icc a b))
    (dB : ∀ s ∈ Icc a b, HasDerivAt B (q s) s)
    (cost : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b),
      ∀ᵐ ω ∂P, -q t * z t ω ≤ g t ω) :
    A ≤ exp (B b - B a) * ∫ ω, z a ω ∂P := by
  refine reverse_gronwall (g := fun t => ∫ ω, g t ω ∂P)
    (m := fun t => ∫ ω, z t ω ∂P) hab cB dB h.drift.integral_prod_left
    (fun t ht => h.mean ht) ?_
  filter_upwards [cost,ae_restrict_mem measurableSet_Ioc,h.drift.prod_right_ae] with t hle ht hi
  rw [←integral_const_mul]
  exact integral_mono_ae ((h.state t (Ioc_subset_Icc_self ht)).const_mul _) hi hle

end Unified.Laplace30.Coarse

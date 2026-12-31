import Unified.Laplace30.OrderMarkedDrift
import Unified.Laplace30.OrderPairs

/-! The physical finite marked sign. The general ordered starts may
be any two density vectors. The last specialization uses the original
cell masses and gives MarkedSign, including t=0. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock Model Forever heat)
open Theory12 (sites semigroup gen gen_test zeroOutside)
open Theory12.DC30 (sliceClock massOp gapBalance gapFlux heat_occ coord_mean marked_flux_sign)
set_option maxHeartbeats 480000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {δ : Stable.Index}
    {N : Stable.MarkedPRM δ P F} {D : Finset ℤ} {M : Model D} {a b : Theory11.State D}
    {X Y : Ω → Theory11.Path D} {R : Ω → ℝ} {C : ℝ}

open Theory12.DC30 (meshDiff massPair seed_delta)
open Theory12 (transition prob_symm)

variable {n : ℕ}
theorem mesh_sign (hn : 0 < n) {M : Model (sites n)} (hl : M.l = 1/(n:ℝ))
    {a b : Theory11.State (sites n)} {X Y : Ω → Theory11.Path (sites n)}
    (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (t v : ℝ≥0) (g : sites n → ℝ) (hg : ∀ i, 0 ≤ g i) {ψ : Theory11.State (sites n) → ℝ}
    (hψ : Measurable ψ) (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x) (hc : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun ω => meshDiff g (X ω t) (Y ω t) * ψ (Y ω v)) P ∧
    (∫ ω, meshDiff g (X ω t) (Y ω t) * ψ (Y ω v) ∂P) ≤
      meshDiff g (semigroup n t *ᵥ a) (semigroup n t *ᵥ b) * ∫ ω, ψ (Y ω v) ∂P := by
  have hr : Measurable (fun ω => ψ (Y ω v)) := hψ.comp (((hy v).adapted v).mono (F.le v) le_rfl)
  have hi (i : sites n) (_ : i ∈ Finset.univ) : Integrable
      (fun ω => g i * ((X ω t i - Y ω t i) * ψ (Y ω v))) P :=
    (meanGap_int hba hb hx hy hr (fun ω => hc (Y ω v)) t i).const_mul _
  simp only [meshDiff,mul_assoc,Finset.sum_mul]
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ hi]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (meanGap_le hn hl hba hb hx hy t v hψ hd hp hc i) (hg i)

theorem dual_mesh (s : ℝ) (g a b : sites n → ℝ) :
    meshDiff g (semigroup n s *ᵥ a) (semigroup n s *ᵥ b) =
      massPair s (fun i => (1/(n:ℝ)) * (a i - b i)) g := by
  simp only [meshDiff,massPair,Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [semigroup,transition,transition,prob_symm (sites n) _ j i]
  ring

theorem marked_cell_masses (hn : 0 < n) {M : Model (sites n)} (hl : M.l = 1/(n:ℝ))
    {X Y : Ω → Theory11.Path (sites n)} (m₀ ν : sites n → ℝ) (hm : 0 ≤ m₀) (hv : 0 ≤ ν)
    (hx : Forever M N (fun _ => 0) (fun _ i => (m₀ i + ν i)/(1/(n:ℝ))) X)
    (hy : Forever M N (fun _ => 0) (fun _ i => m₀ i/(1/(n:ℝ))) Y)
    (t v : ℝ≥0) (g : sites n → ℝ) (hg : ∀ i, 0 ≤ g i) {ψ : Theory11.State (sites n) → ℝ}
    (hψ : Measurable ψ) (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x) (hc : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun ω => meshDiff g (X ω t) (Y ω t) * ψ (Y ω v)) P ∧
    (∫ ω, meshDiff g (X ω t) (Y ω t) * ψ (Y ω v) ∂P) ≤
      massPair t ν g * ∫ ω, ψ (Y ω v) ∂P := by
  have he : 0 < 1/(n:ℝ) := by positivity
  have h := mesh_sign hn hl (fun i =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (hv i)) he.le)
    (fun i => div_nonneg (hm i) he.le) hx hy t v g hg hψ hd hp hc
  have diff : (fun i => (1/(n:ℝ)) * ((m₀ i + ν i)/(1/(n:ℝ)) - m₀ i/(1/(n:ℝ)))) = ν := by
    funext i
    rw [← sub_div,add_sub_cancel_left,mul_div_cancel₀ _ he.ne']
  rw [dual_mesh,diff] at h
  exact h

end Unified.Laplace30.DualOrder.Gap

namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (seed)
open Theory12.DC30 (seed_delta)

theorem marked_sign {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {γ : ℝ} (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (ok : Admissible δ.val γ) (T : ℝ≥0) : MarkedSign N B ok T := by
  intro k μ ν X Y hx hy g hg ψ hψ hd hp hC
  obtain ⟨C,hc⟩ := hC
  have hn : 0 < k+2 := Nat.succ_pos (k+1)
  have hb : 0 ≤ seed (k+2) μ.toMeasure := fun i => div_nonneg measureReal_nonneg (mesh_pos k).le
  have h := (Gap.mesh_sign hn (M := jumpModel B ok k) rfl (seed_order μ ν _) hb hx hy
    T T g hg hψ hd hp (C := C) (fun x => (Real.norm_of_nonneg (hp x)).trans_le (hc x))).2
  rw [FiniteMeasure.toMeasure_add,seed_delta hn] at h
  exact h

end Unified.Laplace30.DualOrder

import Unified.TailJumpLocal
import Unified.TailWhite
import Unified.Local18.TailGrid
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Group13
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem fromEvents {a : MeasurableSpace Ω} (ha : a ≤ m)
    {X Y : Ω → ℝ≥0∞} {K : ℝ≥0∞}
    (ev : ∀ G, MeasurableSet[a] G →
      (∫⁻ ω in G, X ω ∂P) ≤ K * ∫⁻ ω in G, Y ω ∂P) :
    P⁻[X | a] ≤ᵐ[P] fun ω => K * P⁻[Y | a] ω := by
  apply ae_le_of_ae_le_trim
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim ha) (by fun_prop)
  intro G hG _
  rw [lintegral_const_mul _ (measurable_condLExp a P Y),
    setLIntegral_condLExp_trim ha _ _ hG, setLIntegral_condLExp_trim ha _ _ hG]
  exact ev G hG

-- U belongs to the ambient space m. Only the test set G belongs to a.
theorem fromHits {a : MeasurableSpace Ω} (ha : a ≤ m)
    {U : Set Ω} (hu : MeasurableSet[m] U) {Y : Ω → ℝ≥0∞} {K : ℝ≥0∞}
    (ev : ∀ G, MeasurableSet[a] G →
      P (G ∩ U) ≤ K * ∫⁻ ω in G, Y ω ∂P) :
    P⁻[U.indicator (fun _ => (1 : ℝ≥0∞)) | a] ≤ᵐ[P]
      fun ω => K * P⁻[Y | a] ω := by
  refine fromEvents (m := m) (P := P) (a := a) ha
    (X := U.indicator (fun _ => (1 : ℝ≥0∞))) (Y := Y) (K := K) ?_
  intro G hG
  rw [lintegral_indicator hu, lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.restrict_apply hu, inter_comm]
  exact ev G hG

-- Pull back every test in the original conditioning sigma algebra.
theorem descend {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure[m'] Ω'}
    {a : MeasurableSpace Ω} (ha : a ≤ m) {a' : MeasurableSpace Ω'}
    {π : Ω' → Ω} (hp : @MeasurePreserving Ω' Ω m' m π Q P) (had : Measurable[a', a] π)
    {X Y : Ω → ℝ≥0∞} (hx : Measurable[m] X) (hy : Measurable[m] Y)
    {U V : Ω' → ℝ≥0∞} (hu : U =ᵐ[Q] X ∘ π) (hv : V =ᵐ[Q] Y ∘ π)
    {K : ℝ≥0∞} (ev : ∀ G, MeasurableSet[a'] G →
      (∫⁻ ω in G, U ω ∂Q) ≤ K * ∫⁻ ω in G, V ω ∂Q) :
    P⁻[X | a] ≤ᵐ[P] fun ω => K * P⁻[Y | a] ω := by
  refine fromEvents (m := m) (P := P) (a := a) ha (X := X) (Y := Y) (K := K) ?_
  intro G hG
  have e := ev (π ⁻¹' G) (had hG)
  rw [lintegral_congr_ae (ae_restrict_of_ae hu),
    lintegral_congr_ae (ae_restrict_of_ae hv)] at e
  -- Restrict the ambient measure-preserving map, using G in m via ha.
  have hpG := @MeasurePreserving.restrict_preimage Ω' Ω m' m Q P π hp G (ha G hG)
  have hX : (∫⁻ ω in π ⁻¹' G, (X ∘ π) ω ∂Q) = ∫⁻ ω in G, X ω ∂P :=
    @MeasurePreserving.lintegral_comp Ω' Ω m' m _ _ π hpG X hx
  have hY : (∫⁻ ω in π ⁻¹' G, (Y ∘ π) ω ∂Q) = ∫⁻ ω in G, Y ω ∂P :=
    @MeasurePreserving.lintegral_comp Ω' Ω m' m _ _ π hpG Y hy
  rw [hX, hY] at e
  exact e
end Group13

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open ProbabilityTheory
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E]

open scoped InnerProductSpace
variable {ι : Type*} [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {b : HilbertBasis ι ℝ E} {r T : ℝ≥0} {a : ℝ} {H : ℝ≥0 → Ω → ℝ → E}

open Unified.Stable
variable [Countable ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {α : Index} {D : MarkedPRM α P F} {S : Set Point} {M : ℝ≥0 → Ω → E}
  {G : Set Ω}


theorem Jump.group13Tail (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) {l : ℝ} (hl : 0 < l) :
    P⁻[({ω | ENNReal.ofReal l < maximum r T M ω} : Set Ω).indicator
      (fun _ => (1 : ℝ≥0∞)) | F r] ≤ᵐ[P] fun ω => finiteConstant α *
        P⁻[fun z => min 1 (clock α.val r T H z / ENNReal.ofReal (l^α.val)) | F r] ω := by
  have hu : MeasurableSet[m] {ω | ENNReal.ofReal l < maximum r T M ω} :=
    measurableSet_lt measurable_const (maximum_meas j.1 j.2.1 r T)
  exact Group13.fromHits (m := m) (P := P) (a := F r) (F.le r) hu
    (Y := fun z => min 1 (clock α.val r T H z / ENNReal.ofReal (l^α.val)))
    (K := finiteConstant α) (fun _ hG => j.stable_clock_tail h hS hG hl)

theorem Jump.group13Moment (j : Jump b D H r T S M) (h : Pred F H)
    (hS : MeasurableSet S) {q : ℝ} (hq : 1 ≤ q) (hqa : q < α.val) :
    P⁻[fun ω => maximum r T M ω ^ q | F r] ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (stableConst (finiteConstant α).toReal α.val q) *
        P⁻[fun z => clock α.val r T H z ^ (q/α.val) | F r] ω := by
  exact Group13.fromEvents (F.le r) (fun _ hG => j.moment h hS hG hq hqa)

open SheTheorem
theorem Walsh.group13Moment {W : WhiteNoise P F} {h : Pred F H}
    {hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞} (j : Walsh W b h hf M)
    {q : ℝ} (hq : 1 ≤ q) :
    P⁻[fun ω => maximum r T M ω ^ q | F r] ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (gaussConst q) *
        P⁻[fun z => clock 2 r T H z ^ (q/2) | F r] ω := by
  exact Group13.fromEvents (F.le r) (fun _ hG => j.gaussian_maximal_clock hG hq)
end Unified.Tail

#print axioms Group13.fromEvents
#print axioms Group13.fromHits
#print axioms Group13.descend
#print axioms Unified.Tail.Jump.group13Tail
#print axioms Unified.Tail.Jump.group13Moment
#print axioms Unified.Tail.Walsh.group13Moment

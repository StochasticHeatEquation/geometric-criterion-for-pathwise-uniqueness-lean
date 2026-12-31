import Unified.DotTakeover.ShapeBudget
import Unified.Theory09.PhysicalJump

open MeasureTheory Set Filter Polynomial
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09

/-- The four scalar prefactors when each original test is expressed as a
normalized two-point pairing; the first/primitive kernels are the constant
one kernel and the linear kernel ignores its second coordinate. -/
def rawPrefactor (x₀ β : ℝ) (P : ℝ[X]) (i : Fin 4) (z : ℝ) : ℝ :=
  if i = 3 then ∫ v in 0..z, Bsharp x₀ β P v else prefactor (Bsharp x₀ β P) z

def rawKernel (c h x : ℝ) (i : Fin 4) (y y' : ℝ) : ℝ :=
  if i = 1 then originalG (shapeCoordinate c h x y)
  else if i = 2 then originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y')
  else 1

theorem rawKernel_control (c h x : ℝ) (i : Fin 4) :
    Measurable (Function.uncurry (rawKernel c h x i)) ∧ ∀ y y', abs (rawKernel c h x i y y') ≤ 1 := by
  have hm := coordinate_measurable c h x
  by_cases hi : i = 1
  · have he : rawKernel c h x i = fun y _ => originalG (shapeCoordinate c h x y) := by
      funext y y'; simp [rawKernel,hi]
    rw [he]
    constructor
    · change Measurable (fun p : ℝ × ℝ => originalG (shapeCoordinate c h x p.1))
      exact originalG_meas.comp (hm.comp measurable_fst)
    · intro y y'
      rw [← Real.norm_eq_abs]
      exact originalG_bound (shapeCoordinate c h x y)
  · by_cases hj : i = 2
    · have he : rawKernel c h x i = fun y y' =>
        originalK (shapeCoordinate c h x y) (shapeCoordinate c h x y') := by
        funext y y'; simp [rawKernel,hj]
      rw [he]
      constructor
      · change Measurable (Function.uncurry originalK ∘ (fun p : ℝ × ℝ => (shapeCoordinate c h x p.1,shapeCoordinate c h x p.2)))
        have h₁ : Measurable (fun p : ℝ × ℝ => shapeCoordinate c h x p.1) := hm.comp measurable_fst
        have h₂ : Measurable (fun p : ℝ × ℝ => shapeCoordinate c h x p.2) := hm.comp measurable_snd
        exact originalK_meas.comp (h₁.prodMk h₂)
      · intro y y'
        rw [← Real.norm_eq_abs]
        exact originalK_bound (shapeCoordinate c h x y) (shapeCoordinate c h x y')
    · have he : rawKernel c h x i = fun _ _ => 1 := by
        funext y y'; simp [rawKernel,hi,hj]
      rw [he]
      exact ⟨measurable_const,fun _ _ => by norm_num⟩

theorem Bsharp_primitive_control {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ Measurable (fun z => ∫ v in 0..z, Bsharp x₀ β P v) ∧
      (∀ z, 0 ≤ z → abs (∫ v in 0..z, Bsharp x₀ β P v) ≤ M*z) ∧
      (∀ z r, 0 ≤ z → 0 ≤ r → abs ((∫ v in 0..z+r, Bsharp x₀ β P v)-
        ∫ v in 0..z, Bsharp x₀ β P v) ≤ M*r) := by
  obtain ⟨hC,hMe,hI,M,hM,hb⟩ := Bsharp_regular hx hβ P
  have hB (v : ℝ) : ‖Bsharp x₀ β P v‖ ≤ M := by
    by_cases hv : 0 < v
    · simpa [Real.norm_eq_abs] using (hb v hv).1
    · simp [Bsharp,sharp,hv,hM]
  have hInt (a b : ℝ) : IntervalIntegrable (Bsharp x₀ β P) volume a b := by
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp [Real.volume_uIoc]⟩
    exact Integrable.of_bound hMe.aestronglyMeasurable M (Eventually.of_forall hB)
  refine ⟨M,hM,(intervalIntegral.continuous_primitive hInt 0).measurable,?_,?_⟩
  · intro z hz
    simpa [Real.norm_eq_abs,abs_of_nonneg hz] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := z)
        (f := Bsharp x₀ β P) (C := M) (fun v _ => hB v))
  · intro z r hz hr
    rw [intervalIntegral.integral_interval_sub_left (hInt 0 (z+r)) (hInt 0 z)]
    simpa [Real.norm_eq_abs,abs_of_nonneg hr] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := z+r)
        (f := Bsharp x₀ β P) (C := M) (fun v _ => hB v))

theorem rawPrefactor_control {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Fin 4, Measurable (rawPrefactor x₀ β P i) ∧
      (∀ z, 0 ≤ z → abs (rawPrefactor x₀ β P i z) ≤ M*z) ∧
      (∀ z r, 0 ≤ z → 0 ≤ r → abs (rawPrefactor x₀ β P i (z+r) - rawPrefactor x₀ β P i z) ≤ M*r) := by
  obtain ⟨hC,_,_,M,hM,hb⟩ := Bsharp_regular hx hβ P
  obtain ⟨_,hp,hp₁,hp₂⟩ := prefactor_control hC (fun z hz => ⟨(hb z hz).1,(hb z hz).2.1⟩)
  obtain ⟨N,hN,hn,hn₁,hn₂⟩ := Bsharp_primitive_control hx hβ P
  refine ⟨2*M+N,by positivity,fun i => ?_⟩
  by_cases hi : i = 3
  · have he : rawPrefactor x₀ β P i = fun z => ∫ v in 0..z, Bsharp x₀ β P v := by
      funext z; simp [rawPrefactor,hi]
    rw [he]
    exact ⟨hn,fun z hz => (hn₁ z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hz),
      fun z r hz hr => (hn₂ z r hz hr).trans (mul_le_mul_of_nonneg_right (by linarith) hr)⟩
  · have he : rawPrefactor x₀ β P i = prefactor (Bsharp x₀ β P) := by
      funext z; simp [rawPrefactor,hi]
    rw [he]
    exact ⟨hp,fun z hz => (hp₁ z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hz),
      fun z r hz hr => (hp₂ z r hz hr).trans (mul_le_mul_of_nonneg_right (by linarith) hr)⟩

/-- Actual common-stopped raw-jump compensation and centered martingale for
every original test, with original coordinate pullbacks. No stochastic
increment integrability or prefactor smoothness is assumed. -/
theorem stable_all_four_raw_centered {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F} {γ a h : ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    (S : Stable.Solution D γ μ X u) (ha : 0 < a) (hh : a ≤ h)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X])
    (c k x : ℝ) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) (i : Fin 4) :
    let w := weight h k x
    let j := ι.val*γ
    let σ := shapeStop X u a j n T t
    let ν := ((stopped P σ).prod volume).prod (Stable.marks ι)
    let r := fun p : ((Ω × ℝ) × ℝ) × ℝ => fraction u w p.1 * p.2
    let A := rawPrefactor x₀ β B i
    let K := rawKernel c h x i
    let J := physicalJump u w A K
    IntegrableOn (fun p => rate u j p.1 * J p ^ 2) {p | r p ≤ 1} ν ∧
    IntegrableOn (fun p => rate u j p.1 * abs (J p)) {p | 1 < r p} ν ∧
    ∃ I, Stable.Compensated D (pairJump γ u w A K) I ∧
      Adapted F I ∧ Measurable (Function.uncurry I) ∧ (∀ ω, IsCadlag (fun s => I s ω)) ∧
      Integrable (fun ω => I (endTime σ t ω) ω) P ∧ (∫ ω, I (endTime σ t ω) ω ∂P) = 0 := by
  intro w j σ ν r A K J
  obtain ⟨M,hM,hp⟩ := rawPrefactor_control hx₀ hβ B
  obtain ⟨hAm,hA,hd⟩ := hp i
  obtain ⟨hKm,hK⟩ := rawKernel_control c h x i
  have hi := physicalJump_split S ha hh k x hn T t hM hAm hA hd hKm hK
  exact ⟨hi.1,hi.2,pairJump_centered S ha hh k x n T t hM hAm hA hd hKm hK⟩

#print axioms Bsharp_primitive_control
#print axioms rawPrefactor_control
#print axioms rawKernel_control
#print axioms stable_all_four_raw_centered
end Unified.DotTakeover.ShapeGenerator

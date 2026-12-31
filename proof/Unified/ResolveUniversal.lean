import Unified.ResolveCells
import Unified.ResolveDecode
import Unified.ResolveKernel

/-! Pass from the uniform comparison to state-only one-time kernels.
Conditioning is only used on positive probability time-zero events.
The countable scalar representatives are constructed before a solution
or a law for the initial measure is chosen. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift Stable
universe v

structure Family (p : Parameters) {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (ξ : Ω → State) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  base : Evolution p P F ξ X u
  condition : ∀ {B : Set Ω} (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0),
    Evolution p (conditioned hB hp) (conditionedFiltration hB) (fun ω => ξ ω.val)
      (fun t ω => X t ω.val) (fun t ω => u t ω.val)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → State} {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}

theorem white_family (h : WhiteStart W γ ξ X u) :
    Family (white γ h.1.admissible) P F ξ X u :=
  ⟨white_evolution h,fun hB hp => white_evolution (h.condition hB hp)⟩

theorem jump_family (h : JumpStart N γ ξ X u) :
    Family (jump b γ h.1.admissible) P F ξ X u :=
  ⟨jump_evolution h,fun hB hp => jump_evolution (h.condition hB hp)⟩

theorem universal_scalar (p : Parameters) (f : Probe) {l : ℝ} (hl : 1 ≤ l) :
    ∃ R : State → ℝ, Measurable R ∧ (∀ μ, R μ ∈ Icc 0 1) ∧
      ∀ {Δ : Type v} [m : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]
        {ζ : Δ → State} {Y : Paths.Process Δ} {z : Paths.Field Δ},
        Family p Q G ζ Y z → ∀ A : Set State, MeasurableSet A →
        (∫ s in Ioi (0:ℝ), exp (-l*s) * ∫ ω in ζ ⁻¹' A, f.test (Y s.toNNReal ω) ∂Q) =
          ∫ ω in ζ ⁻¹' A, R (ζ ω) ∂Q := by
  obtain ⟨R,hr,hb,hs⟩ := select_scalar.{v} (Possible.{v} p f l) (possible_bounds hl)
    (cells p f hl)
  refine ⟨R,hr,hb,?_⟩
  intro Δ m Q _ G _ _ ζ Y z h A hA
  have hm := h.base.paths.initial_measurable
  have hm' := hm.mono (G.le _) le_rfl
  obtain ⟨L,hL,hL',he,hc⟩ := total_trajectory h.base.paths f hl
  rw [he _ (hm' hA)]
  refine hs hm' hL hL' ?_ A hA
  intro A S hA hs' hp
  have hw := hm hA
  exact ⟨ζ ⁻¹' A,inferInstance,conditioned hw hp,conditionedFiltration hw,_,_,_,
    inferInstance,inferInstance,inferInstance,h.condition hw hp,fun ω => hs' ω.property,
    (hc hw hp).symm⟩

theorem universal_test (p : Parameters) (f : Probe) {t : ℝ≥0} (ht : 0 < t) :
    ∃ d : State → ℝ, Measurable d ∧
      ∀ {Δ : Type v} [m : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]
        {ζ : Δ → State} {Y : Paths.Process Δ} {z : Paths.Field Δ},
        Family p Q G ζ Y z → (∀ᵐ ω ∂Q, d (ζ ω) ∈ Icc 0 1) ∧
        ∀ A : Set State, MeasurableSet A →
          (∫ ω in ζ ⁻¹' A, f.test (Y t ω) ∂Q) = ∫ ω in ζ ⁻¹' A, d (ζ ω) ∂Q := by
  choose R hm hb he using fun n : ℕ =>
    universal_scalar.{v} p f (show 1 ≤ (n:ℝ)+1 by simp)
  refine ⟨fun μ => decode t (fun n => R n μ), (measurable_decode t).comp
    (measurable_pi_iff.mpr hm),?_⟩
  intro Δ m Q _ G _ _ ζ Y z h
  exact decode_spec ht h.base.paths (h.base.paths.initial_measurable.mono (G.le _) le_rfl)
    f R hm hb (fun n => he n h)

theorem universal (p : Parameters) (t : ℝ≥0) :
    ∃ K : Kernel State State, IsMarkovKernel K ∧
      ∀ {Δ : Type v} [m : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
        {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]
        {ζ : Δ → State} {Y : Paths.Process Δ} {z : Paths.Field Δ},
        Family p Q G ζ Y z → Q.map (Y t) = (Q.map ζ).bind K := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h0 | ht
  · subst t
    refine ⟨Kernel.id,inferInstance,?_⟩
    intro Δ m Q _ G _ _ ζ Y z h
    simpa using Measure.map_congr h.base.paths.initial
  let g := fun i => Probe.mk (determiningTest i) (determiningTest_nonneg i)
    (determiningTest_integrable i)
  choose d hm he using fun i => universal_test.{v} p (g i) ht
  obtain ⟨K,hK,hk⟩ := kernel.{v} d hm
  refine ⟨K,hK,?_⟩
  intro Δ m Q _ G _ _ ζ Y z h
  have hm' := h.base.paths.initial_measurable.mono (G.le _) le_rfl
  have hy := (h.base.paths.adapted t).mono (G.le _) le_rfl
  obtain ⟨y,_,hw⟩ := h.base.fixed t ht
  exact hk hm' hy (hw.mono fun ω hω => ⟨y ω,hω⟩) (fun i => (he i h).1)
    (fun i => (he i h).2)

end Unified.Resolve

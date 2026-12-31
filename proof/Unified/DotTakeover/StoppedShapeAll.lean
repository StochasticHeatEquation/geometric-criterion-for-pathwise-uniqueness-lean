import Actual.FullSolution
import Unified.DotTakeover.StoppedShapeUnified
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.DotTakeover.StoppedShapeAll
open Unified.Theory09 Unified.NGL
open Unified.DotTakeover.ShapeGenerator Unified.DotTakeover.ShapeTransform

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω]

/-- The two original power-noise solution clauses on the same actual state
space. Neither constructor requires a nonzero start or a fixed-time density.
The weak equations retain their given drivers. -/
inductive PowerData (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (γ : ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Type u where
  | gaussian (W : WhiteNoise P F) (S : Gaussian.WeakSolution W γ μ X u)
  | stable (a : Stable.Index) (D : Stable.MarkedPRM a P F) (S : Stable.LocalWeakSolution D γ μ X u)

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

omit [IsProbabilityMeasure P] in
/-- At zero initial mass the first strict floor crossing is at time zero.
This does not use uniqueness or any positive lower bound on the start. -/
theorem immediate {A j : ℝ} {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    let σ := shapeStop X u A j n T t
    (∀ᵐ ω ∂P, endTime σ t ω = 0) ∧ stopped P σ = 0 := by
  intro σ
  have hs : ∀ᵐ ω ∂P, σ ω = 0 := by
    filter_upwards [h0] with ω hω
    apply le_antisymm _ (show (0 : WithTop ℝ≥0) ≤ σ ω from bot_le)
    have hf : floorStop (fun s => X s ω) A n ≤ 0 := by
      apply sInf_le
      refine ⟨0, rfl, ?_⟩
      change anchor A (X 0 ω) < _
      rw [hω]
      simpa [anchor] using (show (0:ℝ) < 1/(n:ℝ) by positivity)
    exact (min_le_of_right_le (min_le_of_right_le (min_le_of_left_le hf)))
  constructor
  · filter_upwards [hs] with ω hω
    unfold endTime
    rw [hω, min_eq_right (show (0 : WithTop ℝ≥0) ≤ t from bot_le)]
    rfl
  · unfold stopped
    have hx : {p : Ω × ℝ | (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} =ᵐ[P.prod (volume.restrict (Ioi (0:ℝ)))] (∅ : Set (Ω × ℝ)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)] with p hp ht
      have hpos : (0 : ℝ≥0) < p.2.toNNReal := Real.toNNReal_pos.mpr ht
      have hne : ¬(p.2.toNNReal : WithTop ℝ≥0) ≤ 0 := not_le.mpr (WithTop.coe_lt_coe.mpr hpos)
      simp [hp]
      exact hne
    rw [Measure.restrict_congr_set hx, Measure.restrict_empty]

def alpha (S : PowerData P F γ μ X u) : ℝ :=
  match S with
  | .gaussian _ _ => 2
  | .stable a _ _ => a.val

def generator (S : PowerData P F γ μ X u) (x₀ β : ℝ)
    (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) : Ω × ℝ → ℝ :=
  match S with
  | .gaussian _ _ => NGL.generator X u γ x₀ β p i c h k x
  | .stable a _ _ => StableFinal.generator a X u γ x₀ β p i c h k x

def densityGenerator (S : PowerData P F γ μ X u) (x₀ β : ℝ)
    (p : Polynomial ℝ) (i : Fin 4) (c h k x : ℝ) (v : Ω × ℝ) :=
  densityHeat X u (Bsharp x₀ β p) i c h k x v +
    match S with
    | .gaussian _ _ => ∫ y, rate u (2*γ) (v,y) * densitySecond u x₀ β p c h k x i (v,y)
    | .stable a _ _ => ∫ y, rate u (a.val*γ) (v,y) *
        (∫ b, densityRemainder u x₀ β p c h k x i ((v,y),b) ∂Stable.marks a)


/-- Original stopped-shape-generator lemma, with actual Gaussian/stable
branch and common cap, exact normalized weighted law including zero mass,
all four tests, and actual stopped expectation. -/
theorem stopped_shape_generator (S : PowerData P F γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) {c : ℝ} (hc : 0 < c) (k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (alpha S * γ) n T t
    let V := value (Bsharp x₀ β p) i c h k x
    let Y := fun ω => V (X (endTime σ t ω) ω)
    let Y₀ := fun ω => V (X 0 ω)
    let G := generator S x₀ β p i c h k x
    let I := fun ω => ∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)
    Integrable Y P ∧ Integrable Y₀ P ∧ Integrable G (stopped P σ) ∧ Integrable I P ∧
      (∫ ω, Y ω ∂P) - (∫ ω, Y₀ ω ∂P) = ∫ ω, I ω ∂P := by
  by_cases hμ : μ = 0
  · have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
      rw [← hμ]
      cases S with
      | gaussian W H => exact H.paths.initial
      | stable a D H => exact H.paths.initial
    obtain ⟨he,hs⟩ := immediate (u := u) (A := A) (j := alpha S * γ) hn T t h0
    intro σ V Y Y₀ G I
    have e0 : Y₀ =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [h0] with ω hω
      change V (X 0 ω) = 0
      rw [hω]
      exact value_zero (hA.trans_le hh) c _ _ (by simp [Z, Gaussian.pair])
    have ey : Y =ᵐ[P] Y₀ := by
      filter_upwards [he] with ω hω
      exact congrArg (fun s => V (X s ω)) hω
    have ei : I =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [he] with ω hω
      change (∫ s in Ioc (0:ℝ) (endTime σ t ω : ℝ), G (ω,s)) = 0
      rw [show endTime σ t ω = 0 from hω]
      simp
    have hzero := integrable_const (μ := P) (0:ℝ)
    refine ⟨hzero.congr (ey.trans e0).symm, hzero.congr e0.symm, ?_, hzero.congr ei.symm, ?_⟩
    · rw [show stopped P σ = 0 from hs]
      simp
    · rw [integral_congr_ae ey, integral_congr_ae ei]
      simp
  cases S with
  | gaussian W H =>
    exact StoppedShapeUnified.stopped_shape_generator (.gaussian W ((SHEClosed.Actual.Regularity.gaussian_iff hμ).mpr H)) A hA hn T t hh hc k x hx hβ p i
  | stable a D H =>
    exact StoppedShapeUnified.stopped_shape_generator (.stable a D (((SHEClosed.Actual.Regularity.stable_iff hμ).mpr H).toSolution)) A hA hn T t hh hc k x hx hβ p i

theorem generator_density (S : PowerData P F γ μ X u)
    (A : ℝ) (hA : 0 < A) {n : ℕ} (hn : 0 < n) (T t : ℝ≥0)
    {h : ℝ} (hh : A ≤ h) (c k x : ℝ)
    {x₀ β : ℝ} (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) :
    let σ := shapeStop X u A (alpha S*γ) n T t
    generator S x₀ β p i c h k x =ᵐ[stopped P σ] densityGenerator S x₀ β p i c h k x := by
  by_cases hμ : μ = 0
  · have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
      rw [← hμ]
      cases S with
      | gaussian W H => exact H.paths.initial
      | stable a D H => exact H.paths.initial
    have hs := (immediate (u := u) (A := A) (j := alpha S * γ) hn T t h0).2
    intro σ
    rw [show stopped P σ = 0 from hs]
    simp [Filter.EventuallyEq]
  cases S with
  | gaussian W H =>
    exact StoppedShapeUnified.generator_density (.gaussian W ((SHEClosed.Actual.Regularity.gaussian_iff hμ).mpr H)) A hA hn T t hh c k x hx hβ p i
  | stable a D H =>
    exact StoppedShapeUnified.generator_density (.stable a D (((SHEClosed.Actual.Regularity.stable_iff hμ).mpr H).toSolution)) A hA hn T t hh c k x hx hβ p i

end Unified.DotTakeover.StoppedShapeAll

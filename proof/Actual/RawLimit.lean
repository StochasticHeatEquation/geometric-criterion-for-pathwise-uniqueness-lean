import Actual.Usual
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

def Extracted (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (Z : ∀ n, Ωn n → State) : Prop :=
  ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ) (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Samples ν))),
    StrictMono φ ∧ TendstoInDistribution (fun n => Z (φ n)) atTop (sampleState ν)
      (fun n => Pn (φ n)) (sampleLaw ν) ∧ RawRealization (sampleLaw ν) G (sampleState ν)

theorem extract (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    Extracted Pn (fun n => pairAt (D n) (L n) μ b (hp n) h.range) := by
  obtain ⟨ν,φ,hφ,law,hi⟩ := joint_cut D L μ b hp h hj hc hs
  refine ⟨ν,φ,_,hφ,⟨law.forall_aemeasurable,(sample_meas ν).aemeasurable,?_⟩,
    realize (sample_meas ν) (sample_factors hi)⟩
  have he : ((sampleLaw ν).map (sampleState ν)).toProbabilityMeasure =
      ((ν : Measure State).map id).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective ((sample_map ν).trans Measure.map_id.symm)
  rw [he]
  exact law.tendsto

theorem gaussian_extract (b : Scheme 2) (hj : ∀ n, 2 ≤ j n)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) :
    Extracted Pn (fun n => pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')) :=
  extract D (fun n => atomic δ (hp n)) μ b hp ⟨by norm_num,le_rfl,hg,hg'⟩ hj
    (C:=2) (by norm_num) (fun n => atomic_scale δ (hp n))

theorem stable_extract (b : Scheme δ.val) (hj : ∀ n, 2 ≤ j n)
    (hg : 1/δ.val ≤ γ) (hg' : γ < 1) :
    Extracted Pn (fun n => pairAt (D n) (truncated δ (hp n)) μ b (hp n) (stable_range δ hg hg')) :=
  extract D (fun n => truncated δ (hp n)) μ b hp ⟨δ.property.1,δ.property.2.le,hg,hg'⟩ hj
    (C:=BridgeScale.C δ) (BridgeScale.C_lt_top δ).ne (fun n => truncated_scale δ (hp n))

end SHEClosed.Actual.Tight

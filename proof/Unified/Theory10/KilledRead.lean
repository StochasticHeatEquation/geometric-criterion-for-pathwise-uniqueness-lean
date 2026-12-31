import Unified.Theory10.KilledTest
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}

namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

def massFlow (μ : FiniteMeasure ℝ) (d x : ℝ) :=
  ∫ y, V.density W (d,y) x ∂μ.toMeasure

def initial (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  V.massFlow W (ξ ω) p.1 p.2

def impulse (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) :=
  V.massFlow W μ (p.1 - r.untopA) p.2

def source (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  ∫ z, q (ω,z) * V.density W (lag z p.1) p.2 ∂box p.1.toNNReal univ

variable {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    {q : Ω × ℝ≥0 × ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

include hu hb hc in
theorem density_readings (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (V.initial W ξ + V.source W q)) :
    Readings D hu hb (V.pathDensity W bm).heat T S (V.test W S φ) c H
      (V.initial W ξ + V.source W q)
      (startRead ξ (V.test W S φ) + sourceRead S (V.test W S φ) q) :=
  readings D hu hb _ hc hS h (V.test_meas W S hφ) (V.test_bound W S hB)
    ((start_meas S hξ (V.test_meas W S hφ)).add
      (source_meas hS hq (V.test_meas W S hφ) (V.test_bound W S hB)))

include hu hb hc in
theorem inserted_readings (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (h : ∀ i : ℕ, Capped D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial W ξ) (V.impulse W))) :
    Readings D hu hb (V.pathDensity W bm).heat T S (V.test W S φ) c H
      (beforeInput I (V.initial W ξ) (V.impulse W))
      (startRead ξ (V.test W S φ) + impulseRead S I (impulseTest (V.test W S φ))) :=
  readings D hu hb _ hc hS h (V.test_meas W S hφ) (V.test_bound W S hB)
    ((start_meas S hξ (V.test_meas W S hφ)).add
      (impulse_meas I (V.test_meas W S hφ) S))

end Window
end Unified.Theory10

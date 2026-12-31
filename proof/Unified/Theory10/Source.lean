import Unified.Theory10.Readings
import Unified.Theory10.AdaptIntegral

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

variable {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    {q : Ω × ℝ≥0 × ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

/-- Conditions on the density needed for the source reading. No moment
of the random total mass or predictability of the source is required. -/
structure Density (F : Filtration ℝ≥0 m) (P : Measure Ω) (T : ℝ≥0)
    (q : Ω × ℝ≥0 × ℝ → ℝ) : Prop where
  meas : Measurable q
  known : ∀ t ≤ T, ∀ y, Measurable[F t] (fun ω => q (ω,t,y))
  mass : ∀ᵐ ω ∂P, Integrable (fun p => q (ω,p)) (box T univ)

def sourceRead (S : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ) (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω) :=
  ∫ p, q (ω,p) * f p ∂box S univ

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem source_mem (hS : S ≤ T) (hq : Density F P T q)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    ∀ᵐ ω ∂P, Integrable (fun p => q (ω,p) * f p) (box S univ) := by
  filter_upwards [hq.mass] with ω hw
  exact (hw.mono_measure (box_mono hS univ)).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hB)

omit [F.IsRightContinuous] in
theorem source_meas (hS : S ≤ T) (hq : Density F P T q)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) :
    Measurable[F S] (sourceRead S f q) := by
  refine adapted_integral (hq.meas.mul (hf.comp measurable_snd)) ?_ (source_mem hS hq hf hB)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  have he := (hq.known p.1 (hp.1.2.trans hS) p.2).mono (F.mono hp.1.2) le_rfl
  exact he.mul_const (f p)

def startRead (ξ : Ω → FiniteMeasure ℝ) (f : ℝ≥0 × ℝ → ℝ) (ω : Ω) :=
  massRead f 0 (ξ ω)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem start_meas (S : ℝ≥0) (hξ : Measurable[F 0] ξ) (hf : Measurable f) :
    Measurable[F S] (startRead ξ f) :=
  (massRead_meas hf).comp (measurable_const.prodMk (hξ.mono (F.mono bot_le) le_rfl))

def startFlow (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  HeatStart.evolve (ξ ω) p.1 p.2

def impulseFlow (s : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (p : ℝ × ℝ) :=
  HeatStart.evolve μ (p.1 - s.untopA) p.2

def sourceFlow (q : Ω × ℝ≥0 × ℝ → ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  ∫ z, q (ω,z) * heatKernel (p.1 - z.1) (z.2 - p.2) ∂box p.1.toNNReal univ

include hu hb hc in
theorem density_pairings (hS : S ≤ T) (hξ : Measurable[F 0] ξ) (hq : Density F P T q)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i) (startFlow ξ + sourceFlow q)) :
    Readings D hu hb freeHeat T S (heatTest S φ) c H (startFlow ξ + sourceFlow q)
      (startRead ξ (heatTest S φ) + sourceRead S (heatTest S φ) q) :=
  readings D hu hb freeHeat hc hS h (heatTest_meas S hφ) (heatTest_bound S hφ hB)
    ((start_meas S hξ (heatTest_meas S hφ)).add
      (source_meas hS hq (heatTest_meas S hφ) (heatTest_bound S hφ hB)))

include hu hb hc in
theorem inserted_pairings (hS : S ≤ T) (hξ : Measurable[F 0] ξ)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (h : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) c (H i)
      (beforeInput I (startFlow ξ) impulseFlow)) :
    Readings D hu hb freeHeat T S (heatTest S φ) c H
      (beforeInput I (startFlow ξ) impulseFlow)
      (startRead ξ (heatTest S φ) + impulseRead S I (impulseTest (heatTest S φ))) :=
  readings D hu hb freeHeat hc hS h (heatTest_meas S hφ) (heatTest_bound S hφ hB)
    ((start_meas S hξ (heatTest_meas S hφ)).add
      (impulse_meas I (heatTest_meas S hφ) S))

end Unified.Theory10

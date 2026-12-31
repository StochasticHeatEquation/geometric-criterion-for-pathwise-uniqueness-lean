import SHEUnified.R2.OriginalRemoval

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

universe u

/-- Finite sums of adapted densities and groups of insertions. The same
data determine the field before insertion and the state after insertion. -/
inductive MildSource {Ω : Type u} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m)
    (P : Measure Ω) (T : ℝ≥0) : Type u where
  | empty
  | density (base : MildSource F P T) (q : Ω × ℝ≥0 × ℝ → ℝ) (hq : Density F P T q)
  | inserted {n : ℕ} (base : MildSource F P T) (I : Inserts F n)

def sourceField
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (start : Ω → ℝ × ℝ → ℝ) (density : (Ω × ℝ≥0 × ℝ → ℝ) → Ω → ℝ × ℝ → ℝ)
    (pulse : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ) :
    MildSource F P T → Ω → ℝ × ℝ → ℝ
  | .empty => start
  | .density R q _ => sourceField start density pulse R + density q
  | .inserted R I => beforeInput I (sourceField start density pulse R) pulse

def sourceValue
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω} {T : ℝ≥0}
    (ξ : Ω → FiniteMeasure ℝ) (s : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ) :
    MildSource F P T → Ω → ℝ
  | .empty => startRead ξ f
  | .density R q _ => sourceValue ξ s f R + sourceRead s f q
  | .inserted R I => sourceValue ξ s f R + impulseRead s I (impulseTest f)

theorem source_value_measurable
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {T s : ℝ≥0} (hs : s ≤ T)
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) {f : ℝ≥0 × ℝ → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ p, ‖f p‖ ≤ B) (R : MildSource F P T) :
    Measurable[F s] (sourceValue ξ s f R) := by
  induction R with
  | empty => exact start_meas s hξ hf
  | density R q hq ih => exact ih.add (source_meas hs hq hf hB)
  | inserted R I ih => exact ih.add (impulse_meas I hf s)

theorem finite_source_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : MildSource F P T)
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    (hk : ∀ s φ, Measurable φ → Measurable (K s φ))
    (hK : ∀ s φ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) → ∀ p, ‖K s φ p‖ ≤ B)
    (h : ∀ i : ℕ, HorizonCap D A T U (i+1 : ℝ) c (H i) G)
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (K s)
      (fun φ => sourceValue ξ s (K s φ) R)) :
    StableRemoval D hu hb A T c H X G K (fun s φ => sourceValue ξ s (K s φ) R) := by
  apply stable_removal_from_caps D hu hb hA pc hL hbound hk h hx
  intro d hd hh hhx
  apply assemble_removal D hu hb A hd
  intro s hs
  apply realize D hu hb A hd hh _ (hhx s hs)
  intro φ hm B hB
  exact readings D hu hb A hd hs hh (hk s φ hm) (hK s φ hm B hB)
    (source_value_measurable hs hξ (hk s φ hm) (hK s φ hm B hB) R)

theorem free_finite_source_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : MildSource F P T)
    (h : ∀ i : ℕ, HorizonCap D freeHeat T U (i+1 : ℝ) c (H i)
      (sourceField (startFlow ξ) sourceFlow impulseFlow R))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (heatTest s)
      (fun φ => sourceValue ξ s (heatTest s φ) R)) :
    StableRemoval D hu hb freeHeat T c H X
      (sourceField (startFlow ξ) sourceFlow impulseFlow R)
      heatTest (fun s φ => sourceValue ξ s (heatTest s φ) R) := by
  exact finite_source_removal D hu hb free_heat_restricts pc hL hbound hξ R
    (fun s φ hm => heatTest_meas s hm)
    (fun s φ hm B hB => heatTest_bound s hm hB) h hx

theorem killed_finite_source_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : MildSource F P T)
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)
    (h : ∀ i : ℕ, HorizonCap D (V.pathDensity W bm).heat T U (i+1 : ℝ) c (H i)
      (sourceField (V.initial W ξ) (V.source W) (V.impulse W) R))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) ((V.test W) s)
      (fun φ => sourceValue ξ s ((V.test W) s φ) R)) :
    StableRemoval D hu hb (V.pathDensity W bm).heat T c H X
      (sourceField (V.initial W ξ) (V.source W) (V.impulse W) R)
      (V.test W) (fun s φ => sourceValue ξ s ((V.test W) s φ) R) := by
  exact finite_source_removal D hu hb (window_heat_restricts V W bm) pc hL hbound hξ R
    (fun s φ hm => V.test_meas W s hm)
    (fun s φ hm B hB => V.test_bound W s hB) h hx

end SHEUnified.R2


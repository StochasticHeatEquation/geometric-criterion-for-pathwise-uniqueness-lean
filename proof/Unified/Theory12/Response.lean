import Unified.Theory12.Active
import Mathlib.Analysis.Convex.Measure

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open Couple (shifted shifted_measurable)

variable {A : Set ℝ} {ξ γ : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]

def response (A : Set ℝ) (ξ γ : ℝ) (q : ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) := shifted A ξ γ (q y) (u s ω y)

theorem response_pred (hA : Convex ℝ A) (ξ γ : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    {u : ℝ≥0 → Ω → ℝ → ℝ} (hu : PredictableField F u) :
    PredictableField F (response A ξ γ q u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (shifted_measurable hA.ordConnected.measurableSet ξ γ).comp
    ((hq.comp measurable_snd).prodMk hu)

omit m in
theorem extend_response (A : Set ℝ) (ξ γ : ℝ) (q : ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) :
    zeroExtendField (response A ξ γ q u) =
      emit A ξ γ (q ∘ (fun z => z.2.2)) (zeroExtendField u) := by
  ext z
  by_cases hz : 0 ≤ z.1 <;> simp [zeroExtendField,emit,response,hz,shifted,Set.indicator]

omit [IsProbabilityMeasure P] in
theorem response_L2 (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hA : Convex ℝ A)
    {q : ℝ → ℝ} (hq : Measurable q) {f : ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (plain f) 2 (baseMeasure P)) :
    MemLp (plain (response A ξ γ q f)) 2 (baseMeasure P) :=
  emit_L2 hξ hg hg' hA.ordConnected.measurableSet (hq.comp measurable_snd) hi

omit [IsProbabilityMeasure P] in
theorem response_white_L2 (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {f : ℝ≥0 → Ω → ℝ → ℝ} (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume))) :
    MemLp (zeroExtendField (response Set.univ ξ γ id f)) 2 (volume.prod (P.prod volume)) := by
  rw [extend_response]
  exact emit_L2 hξ hg hg' MeasurableSet.univ measurable_snd.snd hi

theorem stable_boundary (P : Measure Ω) (hA : Convex ℝ A) :
    ∀ᵐ z ∂baseMeasure P, z.2 ∉ frontier A := by
  have hb : ∀ᵐ x : ℝ ∂volume, x ∉ frontier A := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hA.addHaar_frontier volume
  exact Measure.quasiMeasurePreserving_snd.ae hb

omit [IsProbabilityMeasure P] in
theorem response_limit (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hA : Convex ℝ A)
    {f : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (plain f) 2 (baseMeasure P)) (hu : ∀ n, MemLp (plain (u n)) 2 (baseMeasure P))
    (hl : Tendsto (fun n => ∫ z, (plain (u n) z - plain f z)^2 ∂baseMeasure P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (plain (response A ξ γ (midpoint (n+1)) (u n)) z -
      plain (response A ξ γ id f) z)^2 ∂baseMeasure P) atTop (𝓝 0) := by
  let U (n : ℕ) := plain (u (n-1))
  have he : Tendsto (fun n => ∫ z, (U n z - plain f z)^2 ∂baseMeasure P) atTop (𝓝 0) :=
    hl.comp (tendsto_sub_atTop_nat 1)
  have hc := emit_limit hξ hg hg' hA.ordConnected.measurableSet measurable_snd
    (stable_boundary P hA) hi (fun n => hu (n-1)) he
  have h := hc.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, Nat.add_sub_cancel] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem response_white_limit (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {f : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hi : MemLp (zeroExtendField f) 2 (volume.prod (P.prod volume)))
    (hu : ∀ n, MemLp (zeroExtendField (u n)) 2 (volume.prod (P.prod volume)))
    (hl : Tendsto (fun n => ∫ z, (zeroExtendField (u n) z - zeroExtendField f z)^2
      ∂volume.prod (P.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (zeroExtendField (response Set.univ ξ γ id (u n)) z -
      zeroExtendField (response Set.univ ξ γ id f) z)^2 ∂volume.prod (P.prod volume))
      atTop (𝓝 0) := by
  have hc := emit_limit hξ hg hg' MeasurableSet.univ
    (show Measurable (fun z : ℝ × Ω × ℝ => z.2.2) from measurable_snd.snd)
    (by simp) hi hu hl
  simp only [extend_response, emit, shifted, Set.indicator_univ] at hc ⊢
  exact hc

end Unified.Theory12

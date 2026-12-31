import Unified.Local20.SingleGap
import Unified.Theory10.BandRing

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Unified.Conv

namespace SHEUnified.R2
open Unified Unified.Theory10

/-- One family of solutions works for all lower cutoffs. The reading is
scalar, for each test separately. No terminal measure is presumed. -/
theorem unit_density_endpoint
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {M B R L : ℝ} {κ ι : Type*} [Countable ι] [Countable κ]
    (e : HilbertBasis ι ℝ Local20.Hilbert) (d : HilbertBasis κ ℝ Conv.Space)
    (D : Stable.MarkedPRM a P F) {c : ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Local20.Field} {A : Set ℝ}
    (hm : 0 < M) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Local20.Coefficient P B (Local20.Cap.view c))
    (hr : Local20.Supported P R (Local20.Cap.view c))
    (hξ : Measurable[F 0] ξ) (hq : Local20.Cap.Density P F q)
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hc : Multiplier F A c L) :
    ∃ H K, ∃ U : ℝ → ℝ≥0 → Ω → ℝ → ℝ, ∃ J : ℝ → ℝ≥0 → Ω → Conv.Space,
      Local20.Single.Solution d D M (Ioc 0 M) c (Local20.Cap.data ξ q) H K ∧
      Local20.Positive P (Local20.Cap.view H) ∧
      (∀ r, 0 < r → r < M →
        Local20.Single.Solution d D M (Ioc r M) c (Local20.Cap.data ξ q) (U r) (J r) ∧
        Local20.Positive P (Local20.Cap.view (U r))) ∧
      ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → (∀ i, ε i < M) → Tendsto ε atTop (𝓝 0) →
        FieldLimit F P 1 (fun i => U (ε i)) H ∧
        ∀ S : ℝ≥0, S ≤ 1 → ∀ (f : ℝ≥0 × ℝ → ℝ) (C : ℝ), Measurable f →
          (∀ p, ‖f p‖ ≤ C) → ∀ z : Ω → ℝ, ∃ I Y, PairAt D A S M f c H z I Y ∧
            TendstoInMeasure P (fun i => rawRead D S A (ε i) M f c (U (ε i)) z) atTop Y := by
  obtain ⟨H,K,U,J,h,hp,hu,hlim⟩ :=
    Local20.Single.field_limit e d D hm hB hR hb hr hc.pred hξ hq
  refine ⟨H,K,U,J,h,hp,hu,?_⟩
  intro ε he hl ht
  obtain ⟨p,t,s,b,g⟩ := hlim ε he hl ht
  have hfield : FieldLimit F P 1 (fun i => U (ε i)) H := ⟨p,t,s,b,g⟩
  refine ⟨hfield,?_⟩
  intro S hs f C hf hC z
  obtain ⟨I,Y,hpair⟩ := Unified.Theory10.Window.endpoint_exists D ha hm hc hs hfield hf hC z
  exact ⟨I,Y,hpair,raw_limit D ha hA hm hc hs hfield hf hC he ht hpair⟩

end SHEUnified.R2

import Unified.HolderMoments
import Unified.HolderLimit
import Unified.HolderChain
import Unified.HolderStop

/-! Combining the uniform terminal moments with chaining, under the
conditional probability on a positive initial event. The result is written
as an unnormalized integral so null events are included. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {D T : ℝ≥0} {a j q H γ t x y δ : ℝ} {A C : ℝ≥0∞} {L n : ℕ}

open ProbabilityTheory

theorem uniform_event (P : Measure Ω) [IsProbabilityMeasure P]
    (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjq : j < q) (hH : 0 < H)
    (hH' : H < min 1 ((3-a)/a)) (hβ : 1 < H*q) (hC : C < ∞) (L n : ℕ) :
    ∃ (ζ : ℝ) (R : ℝ≥0), 0 < ζ ∧ ∀ {F : Filtration ℝ≥0 m} [F.IsComplete P]
      [F.IsRightContinuous] {u : Paths.Field Ω} {X : Paths.Process Ω}
      {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P →
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞) →
      (∀ {B : Set Ω}, MeasurableSet[F 0] B → P B ≠ 0 →
        ∀ {τ : Ω → WithTop ℝ≥0}, IsStoppingTime F τ → (∀ ω, ω ∉ B → τ ω = 0) →
        ValueBound P[|B] τ ξ X u D a j q C ∧ IncrementBound P[|B] τ ξ X u D a j q H C) →
      ∀ B : Set Ω, MeasurableSet[F 0] B → (∀ ω ∈ B, (ξ ω).mass ≤ (L : ℝ≥0)) →
        (∫⁻ ω in B, holderSize n ζ (recoveredProfile (X D ω)) ∂P) ≤ R * P B := by
  obtain ⟨K,hK,huniform⟩ := uniform_moments hD ha ha2 hj hj2 hjq hH hH' hC L
  have hq := hj.trans hjq.le
  obtain ⟨ζ,R,hζ,hR,hchain⟩ := holder_chain (Ω:=Ω) hq hH hβ hK n
  refine ⟨ζ,R.toNNReal,hζ,?_⟩
  intro F _ _ u X ξ h hf hclock hest B hB hm
  by_cases hb : P B = 0
  · rw [Measure.restrict_eq_zero.mpr hb,lintegral_zero_measure]
    exact zero_le
  have : IsProbabilityMeasure P[|B] := cond_isProbabilityMeasure hb
  have hQ : P[|B] ≪ P := cond_absolutelyContinuous
  have hL : ∀ᵐ ω ∂P[|B], ((ξ ω).mass : ℝ) ≤ L := by
    filter_upwards [ae_cond_mem (F.le _ _ hB)] with ω hw
    exact_mod_cast hm ω hw
  obtain ⟨τ,hτ,hzero,hfinite,hcover⟩ := event_stops h.predictable h.initial_measurable
    (zero_le_one.trans hj) hclock hB hb D
  have hmom (k : ℕ) : EndpointMoments P[|B] (τ k) X D q H K := by
    obtain ⟨hval,hinc⟩ := hest hB hb (hτ k) (hzero k)
    exact huniform h hf hQ hL (hfinite k) (hτ k) hval hinc
  have hx := (h.adapted D).mono (F.le D) le_rfl
  obtain ⟨hval,hinc⟩ := remove_stops (E:=fun k => {ω | (D:WithTop ℝ≥0) ≤ τ k ω})
    (H:=H) (K:=K) hx (hQ.ae_le (hf.reading h.adapted hD).2) (zero_lt_one.trans_le hq)
    (fun k => F.le _ _ ((hτ k).measurableSet_ge D)) hcover
    (fun k => (hmom k).1) (fun k => (hmom k).2)
  have hi := hchain P[|B] _ (measurable_recover.comp hx) hval hinc
  rw [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,← ENNReal.div_eq_inv_mul] at hi
  rw [ENNReal.coe_toNNReal hR.ne]
  exact (ENNReal.div_le_iff hb (measure_ne_top _ _)).mp hi

end Unified.Regular

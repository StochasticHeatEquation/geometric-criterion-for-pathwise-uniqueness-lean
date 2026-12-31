import Unified.Theory10.InsertBudget

open MeasureTheory ProbabilityTheory Set Filter Topology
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
open Unified.Gaussian
open scoped BoundedContinuousFunction
variable {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    {K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ} {Z : (ℝ → ℝ) → Ω → ℝ}
variable {ξ ν : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n} {q : Ω × ℝ≥0 × ℝ → ℝ}
variable {ε : ℕ → ℝ} {J : ℕ → ℝ≥0 → Ω → ℝ} {J₀ : ℝ≥0 → Ω → ℝ}
    {r : ℕ → Ω → ℝ} {r₀ z : Ω → ℝ}
variable {δ : ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem square_stopped (ht : IsStoppingTime F τ) (hp : PredictableField F u)
    (hs : Square P S univ u) : Square P S univ (stopField τ u) := by
  filter_upwards [hs] with ω hw
  have hm : Measurable (vecTest (stopField τ u) ω) :=
    (vec_meas (H := stopField τ u) (F := F) (hp.stopField ht)).comp measurable_prodMk_left
  refine hw.mono hm.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [vecTest,stopField]
  split <;> simp

include hu in
omit [F.IsComplete P] [F.IsRightContinuous] in
/-- On the event S ≤ τ this is a pathwise statement, even for a jump at S. -/
theorem raw_stopped (M δ : ℝ) (ω : Ω) (ht : (S : WithTop ℝ≥0) ≤ τ ω) :
    rawRead D S U δ M f c (stopField τ u) z ω = rawRead D S U δ M f c u z ω := by
  have eq (p : ℝ≥0 × ℝ) (h : p.1 ∈ Ioc 0 S) :
      weighted c (stopField τ u) f ω p = weighted c u f ω p := by
    have he : (p.1 : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr h.2).trans ht
    simp only [weighted,scalarRead,stopField,ite_eq_left (And.intro h.1 he)]
  unfold rawRead tailRead tailDrift
  refine congrArg₂ (· - ·) (congrArg (z ω + ·) ?_) (congrArg (_ * ·) ?_)
  · refine setIntegral_congr_fun (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc)) ?_
    exact fun p hp => congrArg (p.2.2 * ·) (eq (p.1,p.2.1) hp.1)
  exact setIntegral_congr_fun (measurableSet_Ioc.prod hu) (fun p hp => eq p hp.1)

include hu hb hc in
/-- Equality of predictable fields in the time-space measure suffices:
lift the equality to intensity, then use uniqueness of compensation. -/
theorem raw_congr (hδ : 0 < δ) (hd : δ ≤ M)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hs : Square P S univ u) (ht : Square P S univ v)
    (he : ∀ᵐ ω ∂P, vecTest u ω =ᵐ[box S univ] vecTest v ω)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (z : Ω → ℝ) :
    rawRead D S U δ M f c u z =ᵐ[P] rawRead D S U δ M f c v z := by
  have hw : ∀ᵐ ω ∂P, weighted c u f ω =ᵐ[box S U] weighted c v f ω := by
    have hl : box S U ≤ box S univ := Measure.restrict_mono_set _
      (show Ioc 0 S ×ˢ U ⊆ Ioc 0 S ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
    filter_upwards [he] with ω hx
    filter_upwards [ae_mono hl hx] with p e
    exact congrArg (backward c f ω p) e
  have hx := (value_pair D hu hb hc hδ M hp hs hf hB z).1
  have hy := (value_pair D hu hb hc hδ M hq ht hf hB z).1
  have hmark : bandNoise S U δ M c u f =ᵐ[P.prod (intensity a)] bandNoise S U δ M c v f := by
    filter_upwards [lift_tests hu a (read_pred hc hp hf) (read_pred hc hq hf) hw M] with p e
    by_cases h : p.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc δ M
    · have h' : p.2 ∈ Ioc 0 S ×ˢ U ×ˢ Ioc 0 M :=
        ⟨h.1,h.2.1,hδ.trans h.2.2.1,h.2.2.2⟩
      simpa only [bandNoise,weighted,markPart,indicator_of_mem h,indicator_of_mem h'] using e
    simp only [bandNoise,markPart,indicator_of_notMem h]
  filter_upwards [(hx.congr_field hy.predictable hmark).unique hy,hw,
    band_raw D hu hb hδ hd z (backward_sq hc hp hs hf hB),
    band_raw D hu hb hδ hd z (backward_sq hc hq ht hf hB)] with ω hi h e e'
  unfold box at h
  rw [← e,← e',bandValue,bandValue,hi S,tailRead,tailRead,tailDrift,tailDrift,integral_congr_ae h]

include hu hb hc in
theorem raw_until (hδ : 0 < δ) (hd : δ ≤ M)
    (hp : PredictableField F u) (hq : PredictableField F v)
    (hs : Square P S univ u) (ht : Square P S univ v)
    (hτ : IsStoppingTime F τ)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ, (p.1 : WithTop ℝ≥0) ≤ τ ω →
      u p.1 ω p.2 = v p.1 ω p.2)
    (hf : Measurable f) (hB : ∀ p, ‖f p‖ ≤ B) (z : Ω → ℝ) :
    ∀ᵐ ω ∂P, (S : WithTop ℝ≥0) ≤ τ ω →
      rawRead D S U δ M f c u z ω = rawRead D S U δ M f c v z ω := by
  have he' : ∀ᵐ ω ∂P, vecTest (stopField τ u) ω =ᵐ[box S univ] vecTest (stopField τ v) ω := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p e
    simp only [vecTest,stopField]
    split
    · next h => exact e h.2
    rfl
  filter_upwards [raw_congr D hu hb hc hδ hd (hp.stopField hτ) (hq.stopField hτ)
    (square_stopped hτ hp hs) (square_stopped hτ hq ht) he' hf hB z] with ω hw h
  rwa [raw_stopped D hu M δ ω h,raw_stopped D hu M δ ω h] at hw

end Unified.Theory10

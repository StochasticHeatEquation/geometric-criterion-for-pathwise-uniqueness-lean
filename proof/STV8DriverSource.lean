import STV8DriverActual
import Unified.BridgeDomain

/-! The original uncompacted test equation supplies clock finiteness
and the entire sequence of stopped integrals. No extra moment or
uniform-integrability bound is imposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

def PhysicalTests (V : MarkedPRM j P F) (t : ℝ≥0) (B : ℝ≥0 → Set ℝ)
    (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ v ∈ Icc t 2, ∃ (g : Ω → ℝ≥0 → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ),
    Compensated V (mark g) I ∧
    (∀ w r y, r ∉ Ioc t v → g w r y = 0) ∧
    (∀ᵐ z ∂P.prod (ds.prod (volume : Measure ℝ)),
      z.2.1 ∈ Ioc t v → z.2.2 ∉ B z.2.1 → g z.1 z.2.1 z.2.2 = 0) ∧
    ∀ᵐ w ∂P, ∀ r ∈ Icc t v, X v r w = X v t w + (I r w - I t w)

theorem recover_field (hi : Compensated V (mark g) I) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => g p.1.2 p.1.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      mark g (p.1.2,p.1.1,p.2,1)) :=
    hi.predictable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  simpa [mark] using h

theorem recover_finite (hi : Compensated V (mark g) I) (v : ℝ≥0) :
    ∀ᵐ w ∂P, clk j g v w < ∞ :=
  (localCost_iff_amplitude (H:=g) j (fun _ =>
    hi.predictable.measurable.comp (measurable_const.prodMk measurable_id))).mp hi.localCost v

theorem PhysicalTests.stable [F.IsComplete P] {B : ℝ≥0 → Set ℝ} {X : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (h : PhysicalTests V t B X) : StableTests V t B X := by
  intro v hv
  obtain ⟨g,I,hi,early,inside,law⟩ := h v hv
  refine ⟨g,recover_field hi,early,inside,recover_finite hi v,?_⟩
  intro n _
  have zero (w : Ω) (p : Point) (hp : p.1 = 0) : mark g (w,p) = 0 := by
    change g w p.1 p.2.1 * _ = 0
    rw [early _ _ _ (fun hs => (hp.le.trans bot_le).not_gt hs.1),zero_mul]
  let τ := FarPair.cut (clk j g) v n
  refine ⟨_,stop_integral hi.predictable hi.isIntegral zero τ,?_⟩
  filter_upwards [law] with w hw r hr hτ
  have le₁ : (r : WithTop ℝ≥0) ≤ (τ w : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hτ
  have le₂ := (WithTop.coe_le_coe.mpr hr.1).trans le₁
  rw [stoppedProcess_eq_of_le (τ:=fun z => ↑(τ z)) (ω:=w) (u:=I) le₁,stoppedProcess_eq_of_le (τ:=fun z => ↑(τ z)) (ω:=w) (u:=I) le₂]
  exact hw r hr

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.PhysicalTests.stable


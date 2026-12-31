import STV8DriverFamily
import DS5GateRows09

/-! Realize R24 white exits and active cuts simultaneously at every
label of an R16 eligible grid, retaining the same continuation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.RealRows
open RectangleScreen (Label t x)
open Unified.DotTakeover.Zoom (flag)
open scoped NNReal ENNReal ProbabilityTheory Classical
open DS5.Gate09
namespace DS5.RealRows.Sign
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q Q H a β K A D L B k b c C h R p₀ B₀ γ : ℝ}
    {U : Paths.Process Ω} {N : ℕ} {μ : State} {v₀ : Label h → Ω → ℝ}
open DotCM.Canon (Sample history law T driver input qmp_T)
open DS5.Cut (StartReading)
open Unified.Theory07.Killing (s)

theorem white_family (hL : 0 < L)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      (W : WhiteNoise P F) {E : Type u} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
      {μ : State} {X : Paths.Process (Sample W ν)} {u : Paths.Field (Sample W ν)} (reg : Fixed 2)
      {β A : ℝ} , A₀ ≤ A → WhitePath (driver W ν) reg.scheme γ μ X u →
      Room reg (ξ₀ * h^(powerIndex 2 γ)) 1 →
      ∀ {w : Label h → Sample W ν → ℝ},
      ∀ e : DS5.RealRows.Eligible (history W ν) X w (powerIndex 2 γ) β L b C N,
      ∀ {Q H K : ℝ} (D R : ℝ) (hq : 2 < Q) (hk : 0 < K) (hh : 0 < h),
      ∃ (hA : 0 ≤ A) (exit : labels h → Sample W ν → State)
        (cut : labels h → Set (Sample W ν)), ∀ i : labels h,
      let p := seed (law W ν) Q H K hA e hh i
      let θ := physicalT W ν (p.t-h.toNNReal) h.toNNReal p.x
      let Δ := exit i
      let S := cut i
      (∀ T, R14Shift p (driver W ν) T θ) ∧
      Measurable[history W ν p.t] Δ ∧
      (∀ᵐ z ∂law W ν, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) ∧
      Ticket p X θ Δ (.white (driver W ν)) (powerIndex 2 γ) d K₀ p₀ ∧
      MeasurableSet[history W ν p.t] S ∧
          (∀ᵐ z ∂law W ν, z ∈ S → z ∈ selected p X θ Δ (.white (driver W ν))
            (powerIndex 2 γ) d K₀ ∧ θ z ≠ z) ∧
          (∀ᵐ z ∂law W ν, 0 < p.w z → p₀ ≤ (condExp (history W ν (p.t-h.toNNReal)) (law W ν) (flag S)) z) ∧
          ∀ (p₁ n : Trial (law W ν) (history W ν) Q H (powerIndex 2 γ+1/2) K A h)
            (η : Sample W ν → Sample W ν) (J : ℕ) (hj : h = s J),
            p₁.t = p.t → p₁.x = p.x → p₁.w =ᵐ[law W ν] p.w → (∀ᵐ z ∂law W ν, z ∈ p₁.cut ↔ z ∈ S) →
            EditsAt p₁ n X (futureWhite (driver W ν)) θ η Δ d →
            (∀ me : MeasurableSet (p₁.success (R⁻¹/2) R),
              FarPair.OnWalsh (p₁.label D hq hk (hj.symm ▸ Unified.Theory07.Killing.s_pos J) me) (driver W ν)) →
            (∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q' : Measure Ξ) (_ : IsProbabilityMeasure Q')
              (B : ℝ≥0 → Ξ → ℝ), IsBrownianReal B Q' ∧ StartReading p₁ Δ B Q' J) →
            Before.{u,w} p₁ n X θ (futureWhite (driver W ν)) (powerIndex 2 γ) d p₀ J := by
  obtain ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,hp,run⟩ :=
    DS5.Gate09.white_tickets.{u,w,v} hL hγ hγ' hj hq hb hb' hc
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,hp,?_⟩
  intro N hN h he Ω m P pr F rc fc W E n ν pn μ X u reg β A cap sol room w e Q H K D R hQ hk hh
  let ha := hA.le.trans cap
  refine ⟨ha,?_⟩
  have go := run N hN he W ν reg cap sol room e (H:=H) D R hQ hk hh
  choose pos props using go
  have go' (i : labels h) := (props i).2
  choose exit data using go'
  have go'' (i : labels h) := (data i).2.2.2
  choose cut events using go''
  exact ⟨exit,cut,fun i => ⟨(props i).1,(data i).1,(data i).2.1,(data i).2.2.1,events i⟩⟩

#print axioms white_family
end DS5.RealRows.Sign


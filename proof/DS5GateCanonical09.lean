import DS5GateCut09
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex focus)
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open G23.JointLaw (WhiteLaw MarkedLaw whiteRecord MarkedData)
open Group17.StableArray (fullArray)
open DotCM.Mix (restore supportedBox outputBound)
open DS5.Box DS5.Moments DS5.Results DS5.Accepted DS5.Freeze DS5.Gauss
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv BoundedContinuousFunction Classical
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 6400000
universe u
variable {L γ q b C : ℝ}


open Unified.Couple (whiteCode whiteRect)
open Unified.DotTakeover.Zoom (flag)
open SHEUnified.Group19.Killed (Transport)
open DotCM.Mix (physical)
open DotCM (unitCell translate cell_overlap)
open DotCM.Canon (Sample history law T driver input qmp_T)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {E : Type u} [MeasurableSpace E] {h Q H a K A : ℝ}

def physicalT (W : WhiteNoise P F) (ν : Measure E) (s r : ℝ≥0) (x : ℝ) :=
  T W ν (unitCell (physical s r x))

theorem canonical_record (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
    (s r : ℝ≥0) (x : ℝ) (z : Sample W ν) :
    whiteRecord (driver W ν) (physicalT W ν s r x z) =
      DotCM.Mix.edit (physical s r x) (whiteRecord (driver W ν) z) :=
  (congrFun (DotCM.Mix.edit_wire (physical s r x)) (input W ν z).1).symm

theorem canonical_shift (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]
    (p : Trial (law W ν) (history W ν) Q H a K A h)
    (hh : 0 < h) (hu : h ≤ 1) (S : Set (Sample W ν)) :
    R14Shift p (driver W ν) S (physicalT W ν (p.t-h.toNNReal) h.toNNReal p.x) := by
  intro j B
  refine ae_of_all _ fun z => ?_
  let b := physical (p.t-h.toNNReal) h.toNNReal p.x
  change translate (unitCell b) (input W ν z).1 (whiteRect j) =
    (input W ν z).1 (whiteRect j) + _
  rw [DotCM.translate,cell_overlap]
  dsimp only [b]
  rw [trial_box p hh hu]

theorem canonical_white (hL : 0 < L)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) :
    ∃ ξ₀ d A₀ K₀ p₀ : ℝ, 0 < ξ₀ ∧ 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ N : ℕ, 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      (W : WhiteNoise P F) {E : Type u} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
      {Q H K A : ℝ} (p : Trial (law W ν) (history W ν) Q H (powerIndex 2 γ + 1/2) K A h)
      {μ : State} {X : Paths.Process (Sample W ν)} {x : Paths.Field (Sample W ν)} (reg : Fixed 2),
      A₀ ≤ A → SchemePath (.white (driver W ν)) reg.scheme γ μ X x →
      Screen p X (powerIndex 2 γ) L b C N →
      Room reg (ξ₀ * h^(powerIndex 2 γ)) 1 →
      let θ := physicalT W ν (p.t-h.toNNReal) h.toNNReal p.x
      (∀ S, R14Shift p (driver W ν) S θ) ∧
      ∃ Δ : Sample W ν → State, Measurable[history W ν p.t] Δ ∧
        (∀ᵐ z ∂law W ν, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) ∧
        Ticket p X θ Δ (.white (driver W ν)) (powerIndex 2 γ) d K₀ p₀ := by
  obtain ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,w⟩ := physical_white.{u} hL hγ hγ' hj hq hb hb' hc
  refine ⟨ξ₀,d,A₀,K₀,p₀,hξ,hd,hA,hK,ht,?_⟩
  intro N hN h he Ω m P pr F rc fc W E n ν pn Q H K A p μ X x reg cap sol screen room θ
  have hh : 0 < h := he.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := he.trans_le (pow_le_one₀ hb.le hb'.le)
  obtain ⟨Δ,md,hit,ident⟩ := w N hN he p (driver W ν) reg cap sol screen room
  refine ⟨canonical_shift W ν p hh hu,Δ,md,?_⟩
  obtain ⟨_,_,_,_,f₀,rep₀⟩ := choose_reader reg ⟨hγ,hγ'⟩
  let s := p.t-h.toNNReal
  have qmp : QuasiMeasurePreserving θ (law W ν) (law W ν) := qmp_T W ν _
  have path := translated_path (driver W ν) s h.toNNReal p.x reg sol rep₀ qmp
    (ae_of_all _ (canonical_record W ν s h.toNNReal p.x))
  have ord : ∀ᵐ z ∂law W ν, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z := by
    filter_upwards [path,ident rep₀] with z hz hy hw
    exact (hz p.t).trans (hy hw)
  exact ⟨ord,landing_ticket hd hh hit ord⟩

#print axioms canonical_record
#print axioms canonical_shift
#print axioms canonical_white
end DS5.Gate09

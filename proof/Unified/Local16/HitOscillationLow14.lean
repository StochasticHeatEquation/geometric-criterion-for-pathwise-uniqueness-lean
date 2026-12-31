import Unified.Local16.HitOscillationEntropy14
import Unified.Local16.ShortLaplaceMarginal14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Stable Unified.Local16 Unified.Local16.Window05
open G23.JointLaw (Regular WhiteLaw MarkedLaw Joint WhiteData MarkedData)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Unified.Local16.Strong.cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {γ α d : ℝ}
theorem paperGrid_cut_valid (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2)
    (hD0 : 4 ≤ g.D0) (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (x R H0 c0 C0 C1 A : ℝ) :
    let v := g.v (massPower α γ)
    let H := g.H α γ X Y x R H0 c0 C0 C1 A
    Monotone v ∧ (∀ i, MeasurableSet[F (v i)] (H i)) ∧
      (∀ i, v i ≤ g.T) ∧
      (∀ i, (g.τ:ℝ) ≤ ((g.T-v i:ℝ≥0):ℝ) ∧ ((g.T-v i:ℝ≥0):ℝ) ≤ 2*(g.τ:ℝ)) ∧ g.T ≤ 2 := by
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hT : g.T ≤ 2 := (samplingTerminal_le_time g.t g.i ht hD0).trans
    (ht'.trans (show (3/2:ℝ≥0) ≤ 2 by exact_mod_cast (show (3/2:ℝ) ≤ 2 by norm_num)))
  have hr := fun i => actual_sampling_grid_range hq g.bStar (massPower α γ) g.s1 i
  exact ⟨sampleGrid_mono g.s1 g.q (g.Δ (massPower α γ)) (g.J (massPower α γ)),
    fun i => sampleH_meas hx hy ho (fun j => le_self_add.trans (hr j).1) i,
    fun i => (hr i).2.1,fun i => (hr i).2.2,hT⟩

theorem paperGrid_low_white (W : WhiteNoise P F) {b : Regular 2}
    (hg : RootAux.Admissible 2 γ) (hX : WhitePath W b.val γ μ X u)
    (hY : WhitePath W b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0)
    (x R H0 c0 C0 C1 A C err : ℝ) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hShort : ShortLaplaceGrid (WhiteLaw.{0} b γ) (g.v (massPower 2 γ)) g.T
      (outerBall x R g.q) (g.η^2) C err (massPower 2 γ)) :
    let Q := Bias.law P (ratio X Y d) 2
    let H := g.H 2 γ X Y x R H0 c0 C0 C1 A
    let B := outerBall x R g.q
    (∫⁻ ω in hit H ∩ low X g.T B (g.η^2), normalized X Y g.T (testOne B) ω ∂Q) ≤
      ENNReal.ofReal ((Real.exp 1*C)*g.η^2*(g.τ:ℝ)^(-massPower 2 γ)) * Q (hit H) +
        ENNReal.ofReal (Real.exp 1*g.η^2*(err/d)) := by
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hζ : 0 < g.η^2 := sq_pos_of_pos (samplingEta_pos hq g.bStar)
  have hτ : 0 < (g.τ:ℝ) := samplingTau_pos hq
  obtain ⟨hv,hH,hvt,hδ,hT⟩ := paperGrid_cut_valid (α:=2) (γ:=γ) g ht ht' hD0
    hX.data.adapted hY.data.adapted ho x R H0 c0 C0 C1 A
  have h := biased_hit_low_mass_white W hg hX hY hord hd hζ Metric.isOpen_ball.measurableSet hτ
    hC herr hv hH hvt hδ hT hShort
  simpa only [outerBall,mul_comm,mul_left_comm,mul_assoc] using h

theorem paperGrid_low_marked {a : Index} (W : MarkedPRM a P F) {b : Regular a.val}
    (hg : RootAux.Admissible a.val γ) (hX : MarkedPath W b.val γ μ X u)
    (hY : MarkedPath W b.val γ ν Y w) (hord : ν.toMeasure ≤ μ.toMeasure)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (g : PaperGrid) (ht : 5/4 ≤ g.t) (ht' : g.t ≤ 3/2) (hD0 : 4 ≤ g.D0)
    (x R H0 c0 C0 C1 A C err : ℝ) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hShort : ShortLaplaceGrid (MarkedLaw.{0} (α:=a) b γ) (g.v (massPower a.val γ)) g.T
      (outerBall x R g.q) (g.η^2) C err (massPower a.val γ)) :
    let Q := Bias.law P (ratio X Y d) 2
    let H := g.H a.val γ X Y x R H0 c0 C0 C1 A
    let B := outerBall x R g.q
    (∫⁻ ω in hit H ∩ low X g.T B (g.η^2), normalized X Y g.T (testOne B) ω ∂Q) ≤
      ENNReal.ofReal ((Real.exp 1*C)*g.η^2*(g.τ:ℝ)^(-massPower a.val γ)) * Q (hit H) +
        ENNReal.ofReal (Real.exp 1*g.η^2*(err/d)) := by
  have hq : 0 < g.q := samplingUnit_pos g.i hD0
  have hζ : 0 < g.η^2 := sq_pos_of_pos (samplingEta_pos hq g.bStar)
  have hτ : 0 < (g.τ:ℝ) := samplingTau_pos hq
  obtain ⟨hv,hH,hvt,hδ,hT⟩ := paperGrid_cut_valid (α:=a.val) (γ:=γ) g ht ht' hD0
    hX.data.adapted hY.data.adapted ho x R H0 c0 C0 C1 A
  have h := biased_hit_low_mass_marked W hg hX hY hord hd hζ Metric.isOpen_ball.measurableSet hτ
    hC herr hv hH hvt hδ hT hShort
  simpa only [outerBall,mul_comm,mul_left_comm,mul_assoc] using h

#print axioms paperGrid_cut_valid
#print axioms paperGrid_low_white
#print axioms paperGrid_low_marked
end SHEG14.FirstHit

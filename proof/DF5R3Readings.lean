import DF5R3Affinity

/-! Both observables in the deterministic physical window, from the very
same disintegration. The integrability statement refers to the restarted
pair, including on samples where one of the two initial states is zero. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode CriticalGeometry
variable {Ω U : Type*} [m : MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {γ k h s x α ρ : ℝ}
    {μ ν : FiniteMeasure ℝ} {Φ : FiniteMeasure ℝ → ℝ}


def expected (μ ν : FiniteMeasure ℝ) (Φ : FiniteMeasure ℝ → ℝ) (k ρ h x d : ℝ) :=
  affinityRead Φ k (402*h) x (μ,ν) - (402:ℝ)^ρ * d

def future {S : Type*} (X Y : Paths.Process S)
    (Φ : FiniteMeasure ℝ → ℝ) (k h x : ℝ) (z : S) :=
  affinityRead Φ k h x (X (401*h).toNNReal z,Y (401*h).toNNReal z)

def Reads (Q : Measure (PairFull U)) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (γ k ρ h s x : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  Integrable (affinityTest Φ k h x) Q ∧
  zoomLoss P F Φ X Y k ρ h (s+2*h) x ω =
    expected (X (baseTime s h) ω) (Y (baseTime s h) ω) Φ k ρ h x
      (∫ z, affinityTest Φ k h x z ∂Q) ∧
  compactMoment P F u v γ k h s x n ω = ∫ z, bandTest γ k h (400*h) x n z ∂Q

theorem readings (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : massInput P μ X) (my : massInput P ν Y)
    (mΦ : Measurable Φ) (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (hh : 0 < h) (hs : 400*h < s) (γ k ρ x : ℝ) (n : ℕ)
    {g : Ω → U} {R : Kernel (Mark.View (F (baseTime s h))) (PairFull U)} [IsMarkovKernel R]
    (hz : Measurable (pack (cutPath s h X) (cutPath s h Y) (cutField s h u) (cutField s h v) g))
    (hc : HasCondDistrib (pack (cutPath s h X) (cutPath s h Y) (cutField s h u) (cutField s h v) g)
      (Mark.see (F (baseTime s h))) R P)
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    (pu : Paths.PredictableField G.predictable (cutField s h u)) (hu : LocalField P (cutField s h u))
    (pv : Paths.PredictableField G.predictable (cutField s h v)) (hv : LocalField P (cutField s h v)) :
    ∀ᵐ ω ∂P, Reads (R (Mark.see (F (baseTime s h)) ω)) P F X Y u v Φ γ k ρ h s x n ω := by
  have he := affinity_shift X Y u v g Φ hh hs k x
  have hi := affinity_int px py mx my mΦ dom hh hs k x
  rw [← he] at hi
  have h₁ := conditional_integrable (F.le (baseTime s h)) hz hc (affinity_meas mΦ k h x) hi
  have h₂ := conditional_read (F.le (baseTime s h)) hz hc (affinity_meas mΦ k h x) hi
  rw [he] at h₂
  have h₃ := band_conditional (F.le (baseTime s h)) pu hu pv hv hz hc hh
    (by positivity : 0 ≤ 400*h) γ k x n
  rw [band_shift u v hh hs] at h₃
  filter_upwards [h₁,h₂,h₃] with ω h1 h2 h3
  refine ⟨h1,?_,h3⟩
  rw [← h2]
  simp only [zoomLoss,defect,expected,affinityRead,atZoom,baseTime,
    show s+2*h-402*h = s-400*h by ring]

theorem read_on_fibre {S : Type*} [mS : MeasurableSpace S] {M : Measure S} [IsProbabilityMeasure M]
    {G : Filtration ℝ≥0 mS} [G.IsComplete M] [G.IsRightContinuous]
    {X' Y' : Paths.Process S} {u' v' : Paths.Field S} {g : S → U}
    {Q : Measure (PairFull U)} {ω : Ω} {n : ℕ}
    (mΦ : Measurable Φ) (hh : 0 < h)
    (rd : Reads Q P F X Y u v Φ γ k ρ h s x n ω)
    (pu : Paths.PredictableField G.predictable u') (hu : LocalField M u')
    (pv : Paths.PredictableField G.predictable v') (hv : LocalField M v')
    (hz : Measurable (pack X' Y' u' v' g)) (he : M.map (pack X' Y' u' v' g) = Q) :
    Integrable (future X' Y' Φ k h x) M ∧
    zoomLoss P F Φ X Y k ρ h (s+2*h) x ω =
      expected (X (baseTime s h) ω) (Y (baseTime s h) ω) Φ k ρ h x
        (∫ z, future X' Y' Φ k h x z ∂M) ∧
    compactMoment P F u v γ k h s x n ω = ∫ z, band u' v' γ k h (400*h) x n z ∂M := by
  obtain ⟨hi,hl,hb⟩ := rd
  have ma : AEStronglyMeasurable (affinityTest Φ k h x) Q :=
    (affinity_meas mΦ k h x).aestronglyMeasurable
  have b := band_on_fibre pu hu pv hv hz he hh (by positivity : 0 ≤ 400*h) γ k x n
  rw [← he] at hi hl ma
  rw [integral_map hz.aemeasurable ma] at hl
  exact ⟨(integrable_map_measure ma hz.aemeasurable).mp hi, hl, hb.trans b⟩

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.readings
#print axioms SHEUnified.Group11.Fibre.DF5.readings
#check @SHEUnified.Group11.Fibre.DF5.read_on_fibre
#print axioms SHEUnified.Group11.Fibre.DF5.read_on_fibre

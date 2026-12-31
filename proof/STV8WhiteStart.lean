import STV8WhiteNoise
import STV8WhiteElapsed

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace ProbabilityTheory
open Unified Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure Unified.Theory11.White43
open OrderChain OrderChain.StabilityB
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DS5.RealRows
open scoped Unified.Conv
namespace SHEUnified.PairFive.Separate.Absolute.L56
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

open Unified.Local16 Unified.Local16.ClockRoot
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight (PlaneL ind)
open SHEClosed.Actual.Tight.Series (WhitePath)
variable {γ : ℝ} {μ : State} {reg : Fixed 2} {u v : Paths.Field Ω} {ξ ζ : Ω → State} {l : ℝ≥0}

open SHEUnified.PairFive.Restart (afterCut)
variable {I J' : ℝ≥0 → Ω → ℝ}

theorem changed_start (e : Canonical.Early p D X N θ η δ k d p₀ L₀) :
    ∀ᵐ z ∂P, (X p.t ∘ raise D θ) z = X p.t z + D.indicator δ z := by
  filter_upwards [e.onCut] with z hz
  by_cases h : z ∈ D
  · simpa [raise,h] using (hz h).1
  simp [raise,h]

theorem total_real (x : State) : total x = (x.mass:ℝ) := by
  simp only [total,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem changed_mass (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (f : ShiftMap (Shift.white W p.t) (raise D θ))
    (m₀ : ∀ᵐ z ∂P, ∀ t, ((X (p.t+t) z).mass:ℝ) = ((X p.t z).mass:ℝ) + I t z)
    (idJ : ∀ᵐ z ∂P, ∀ t, I t (raise D θ z) = J' t z) :
    ∀ᵐ z ∂P, ∀ t, gapAt D X p.t θ id t z =
      ((D.indicator δ z).mass:ℝ) + (J' t z - I t z) := by
  filter_upwards [m₀,f.qp.ae m₀,idJ,changed_start e] with z hz hi hj h0 t
  have eq : gapAt D X p.t θ id t z =
      total (X (p.t+t) (raise D θ z)) - total (X (p.t+t) z) := by
    by_cases h : z ∈ D <;> simp [gapAt,SHEUnified.PairFive.Restart.afterCut,raise,h]
  have add : ((X p.t (raise D θ z)).mass:ℝ) =
      ((X p.t z).mass:ℝ) + ((D.indicator δ z).mass:ℝ) := by
    change X p.t (raise D θ z) = _ at h0
    rw [← total_real,← total_real,← total_real,h0,total_add]
  rw [eq,total_real,total_real,hi t,hz t,hj t,add]
  abel

end SHEUnified.PairFive.Separate.Absolute.L56

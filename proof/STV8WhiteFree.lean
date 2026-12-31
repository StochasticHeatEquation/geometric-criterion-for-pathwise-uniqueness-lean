import STV8WhiteStart
import STV8WhitePair
import STV8WhiteProbe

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
set_option maxHeartbeats 1150000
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

attribute [local irreducible] SheTheorem.localIntegral

/-- Same driver and physical start. There is no input moment condition,
mild equation, order after the cut, or new coupling hypothesis. -/
theorem physical_reading
    (sol : WhitePath W reg.scheme γ μ X u)
    (md : Measurable[F p.t] δ)
    (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (i : InverseRead W p.t θ η) :
    Nonempty (FreeReading W p (D.indicator δ) (gapAt D X p.t θ id)) := by
  have hg : 0 ≤ γ := le_trans (by norm_num : 0 ≤ 1/(2:ℝ)) sol.range.1
  have hg' := sol.range.2.le
  have known : Measurable[F p.t] (D.indicator δ) := md.indicator e.swap.forward.cut
  let V := Shift.white W p.t
  let y := fun s => u (p.t+s)
  let ψ := raise D θ
  let x := fun s z => y s (ψ z)
  have f : ShiftMap V ψ := shifted e i
  have fall : Readable P (laterF F p.t) (X p.t) y :=
    moved_readable (d:=.white W) (b:=reg) (γ:=γ) (μ:=μ) (X:=X) (u:=u) sol p.t
  have pr : WalshProbe V reg γ (X p.t) y := actual_probes (b:=reg) sol p.t
  have u₀ : Strong.Window (.white V) reg γ (X p.t) y := walsh_window fall hg hg' pr
  have v₀ : Strong.Window (.white V) reg γ (X p.t ∘ ψ) x :=
    walsh_window (shifted_readable f fall) hg hg' (shifted_probes f pr)
  obtain ⟨I,ri,mi⟩ := actual_mass (reg:=reg) sol p.t
  obtain ⟨J,rj,mj⟩ := shifted_read f ri
  have rj' : WhiteRead45 V (amp reg γ x) J := by
    have eq : (fun s z => amp reg γ y s (ψ z)) = amp reg γ x := by
      funext s z b
      simp only [amp,SHEClosed.Actual.amplitude,x]
    rw [← eq]
    exact rj
  exact pair_reading hg hg' v₀ u₀ (changed_start e) known rj' ri
    (changed_mass e f mi mj)

end SHEUnified.PairFive.Separate.Absolute.L56
#print axioms SHEUnified.PairFive.Separate.Absolute.L56.physical_reading

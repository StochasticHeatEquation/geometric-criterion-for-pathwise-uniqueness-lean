import STV8WhiteReading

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
set_option maxHeartbeats 620000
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

open Gaussian Theory15
open scoped Unified.Theory15.AfterCut
attribute [local irreducible] SheTheorem.localIntegral Theory15.AfterCut.observe

/-- The deterministic shift is the physical post-cut noise, including
its original versions on all deterministic spatial rectangles. -/
private theorem shift_probe {W : WhiteNoise P F} (r T : ℝ≥0)
    {H K : ℝ≥0 → Ω → ℝ → ℝ} {E : Ω → ℝ}
    (p : PredictableField F H) (l : LocallySquareIntegrable P H)
    (e : ∀ᵐ w ∂P, E w = Real.sqrt 2 * (localIntegral W p l (r+T) w - localIntegral W p l r w))
    (hK : K = fun s w => H (r+s) w) :
    ∃ (k : PredictableField (Shift.filtration (τ:=fun _ => r) (at_stop F r)) K)
      (c : LocallySquareIntegrable P K),
      ∀ᵐ w ∂P, E w = Real.sqrt 2 * localIntegral
        (Shift.white W r) k c T w := by
  subst K
  refine ⟨Shift.realField (τ:=fun _ => r) (at_stop F r) p,Shift.local_shift (fun _ => r) l,?_⟩
  filter_upwards [e,(white_rect45 W r).localIntegral_shift p l] with w hw hh
  exact hw.trans (congrArg (Real.sqrt 2 * ·) (hh T).symm)

theorem actual_probes {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (r : ℝ≥0) :
    WalshProbe (Shift.white W r) b γ (X r)
      (fun t => u (r+t)) := by
  intro T G
  have q : SchemePath (.white W) b.scheme γ μ X u := x
  obtain ⟨M,j,_⟩ := mild_on_short q r T
  have he := moved_pair (b:=b) q r T j G
  obtain ⟨_,_,j⟩ := j
  have hs := j.scalarize (AfterCut.observe r (r+T) (move r G))
  rw [AfterCut.scalar] at hs
  obtain ⟨p,l,e⟩ := hs
  let H := integrand 1 (amplitude b.scheme γ u)
    (AfterCut.after r ((move r G).potential (r+T)))
  have hH : integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (G.potential T) =
      fun s w => H (r+s) w := by
    funext s w y
    simp only [H,Gaussian.integrand,move_potential,SHEClosed.Actual.amplitude]
  have hE : ∀ᵐ w ∂P, obsErr T G (X r) (fun t => u (r+t)) w =
      Real.sqrt 2 * (localIntegral W p l (r+T) w - localIntegral W p l r w) := by
    filter_upwards [he,e,j.zero] with w hw hm hz
    rw [hw,mul_sub,← hm (r+T),← hm r,hz r le_rfl,inner_zero_right,sub_zero]
  exact shift_probe (W:=W) r T (H:=H)
    (K:=integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (G.potential T))
    (E:=obsErr T G (X r) (fun t => u (r+t))) p l hE hH


def amp (reg : Fixed 2) (γ : ℝ) (u : Paths.Field Ω) : ScalarField Ω :=
  fun t z y => amplitude reg.scheme γ u t z y

theorem actual_mass
    (x : WhitePath W reg.scheme γ μ X u) (l : ℝ≥0) :
    ∃ I, WhiteRead45 (Shift.white W l) (amp reg γ (fun t => u (l+t))) I ∧
      ∀ᵐ z ∂P, ∀ t, ((X (l+t) z).mass:ℝ) = ((X l z).mass:ℝ) + I t z := by
  have ha : ClockRoot.WhiteEquation W reg.scheme γ μ X u := ⟨x.data,x.equation⟩
  obtain ⟨p₁,l₁,_,e⟩ := RegularizedBounds.white_identity x.data (Gaussian.root_input W ha)
  let b := Gaussian.integrand 1 (amplitude reg.scheme γ u) 1
  let r : Ω → ℝ≥0 := fun _ => l
  let ps : PredictableField (laterF F l) (Shift.shiftH r b) := Shift.realField (τ:=r) (at_stop F l) p₁
  let ls : LocallySquareIntegrable P (Shift.shiftH r b) := Shift.local_shift r l₁
  let J := fun t z => Real.sqrt 2 * localIntegral (Shift.white W l) ps ls t z
  have hJ : WhiteRead45 (Shift.white W l) (Shift.shiftH r b) J := ⟨ps,ls,rfl⟩
  have eq : amp reg γ (fun t => u (l+t)) = Shift.shiftH r b := by
    funext s z y
    simp [amp,b,r,Shift.shiftH,Gaussian.integrand,SHEClosed.Actual.amplitude]
  refine ⟨J,eq.symm ▸ hJ,?_⟩
  have hs : ∀ᵐ z ∂P, ∀ t, J t z = Real.sqrt 2 * localIntegral W p₁ l₁ (l+t) z -
      Real.sqrt 2 * localIntegral W p₁ l₁ l z :=
    white_relative45 (l:=l) (H:=b)
      (J:=fun s z => Real.sqrt 2 * localIntegral W p₁ l₁ s z) ⟨p₁,l₁,rfl⟩ hJ
  filter_upwards [e,hs] with z hz hi t
  rw [hz (l+t),hz l,hi t,add_assoc,add_comm (_ * _ : ℝ) (_ - _),sub_add_cancel]
end SHEUnified.PairFive.Separate.Absolute.L56

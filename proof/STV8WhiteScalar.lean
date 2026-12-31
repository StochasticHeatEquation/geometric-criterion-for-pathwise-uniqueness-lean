import STV8WhitePrefix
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
set_option maxHeartbeats 680000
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

variable {I I' J' : ℝ≥0 → Ω → ℝ} {f g b : ScalarField Ω}

theorem truncate (e : WhiteRead45 W f I) (t : ℝ≥0) :
    ∃ J, WhiteRead45 W (timeWindow 0 t f) J ∧ I t =ᵐ[P] J t := by
  obtain ⟨p₁,l₁,rfl⟩ := e
  have it : LocallySquareIntegrable P (timeWindow 0 t f) := by
    intro s
    filter_upwards [l₁ s] with z hz
    refine ne_top_of_le_ne_top hz (lintegral_mono fun q => lintegral_mono fun y => ?_)
    simp only [timeWindow]
    split_ifs <;> simp
  let J := fun s z => Real.sqrt 2 * localIntegral W (p₁.timeWindow 0 t) it s z
  have hJ : WhiteRead45 W (timeWindow 0 t f) J := ⟨_,_,rfl⟩
  refine ⟨J,hJ,?_⟩
  have eq := white_local45 W (show 0 ≤ t from bot_le)
    (show WhiteRead45 W f (fun s z => Real.sqrt 2 * localIntegral W p₁ l₁ s z)
      from ⟨p₁,l₁,rfl⟩) hJ (fun _ _ _ => rfl)
  filter_upwards [eq] with z hz
  simpa only [(localIntegral_spec W p₁ l₁).2.1,Pi.zero_apply,mul_zero,sub_zero] using hz.symm

theorem sub_read (a : WhiteRead45 W f I) (a' : WhiteRead45 W g I')
    (j : WhiteRead45 W b J') (eq : b = timeWindow 0 T f - timeWindow 0 T g) :
    ∀ᵐ z ∂P, I T z - I' T z = J' T z := by
  obtain ⟨_,⟨p₁,l₁,rfl⟩,e₁⟩ := truncate a T
  obtain ⟨_,⟨p₂,l₂,rfl⟩,e₂⟩ := truncate a' T
  obtain ⟨p₃,l₃,rfl⟩ := j
  filter_upwards [e₁,e₂,walsh_local_sub W p₁ p₂ p₃ eq l₁ l₂ l₃ T] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_sub]

theorem sub_gap (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (e : WhiteRead45 W (amp reg γ v) I)
    (e' : WhiteRead45 W (amp reg γ u) I')
    (j : WhiteRead45 W (freeTest45 T (channel reg γ v u) (changes v u)) J') :
    ∀ᵐ z ∂P, I T z - I' T z = J' T z := by
  apply sub_read e e' j
  funext s z y
  by_cases hs : s ∈ Ioc 0 T
  · simp only [freeTest45,integrand45,if_pos hs,Pi.sub_apply,timeWindow,
      channel_mul reg hg hg',mul_one]
    rfl
  simp only [freeTest45,integrand45,if_neg hs,Pi.sub_apply,timeWindow,sub_zero]

end SHEUnified.PairFive.Separate.Absolute.L56

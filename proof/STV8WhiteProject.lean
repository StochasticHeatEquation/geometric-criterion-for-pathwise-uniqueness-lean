import STV8WhiteEnergy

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
set_option maxHeartbeats 850000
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

/-- Scalarize the two Hilbert-space Walsh integrals and subtract them
on the same noise, at one deterministic terminal time. -/
theorem project
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (v₀ : Strong.Window (.white W) reg γ ζ v)
    (u₀ : Strong.Window (.white W) reg γ ξ u)
    {A B : ℝ≥0 → Ω → Space}
    (a : (Driver.white W).Integral Conv.basis T
      (Conv.integrand T 1 (amplitude reg.scheme γ v)) A)
    (b : (Driver.white W).Integral Conv.basis T
      (Conv.integrand T 1 (amplitude reg.scheme γ u)) B)
    (x : Space) :
    ∀ᵐ z ∂P, ⟪x,walsh45 W T (channel reg γ v u) (changes v u) z⟫ =
      ⟪x,A T z⟫ - ⟪x,B T z⟫ := by
  obtain ⟨pc,hn,hc⟩ := channel_control reg hg hg' v₀.pred u₀.pred
  have ft := (pair_energy v₀ u₀ pc hc T).1
  obtain ⟨I,⟨pI,lI,rfl⟩,ei⟩ := walsh_read45 W x pc hn hc ft
  obtain ⟨_,_,ja⟩ := a
  obtain ⟨_,_,jb⟩ := b
  obtain ⟨pa,la,ea⟩ := ja.scalarize x
  obtain ⟨pb,lb,eb⟩ := jb.scalarize x
  have eq : integrand45 T (channel reg γ v u) (changes v u) (row45 T x) =
      (fun t z y => ⟪x,Tail.window 0 T (Conv.integrand T 1 (amplitude reg.scheme γ v)) t z y⟫) -
      (fun t z y => ⟪x,Tail.window 0 T (Conv.integrand T 1 (amplitude reg.scheme γ u)) t z y⟫) := by
    funext s z y
    by_cases hs : s ∈ Ioc 0 T
    · simp only [integrand45,Tail.window,if_pos hs,Pi.sub_apply,channel_mul reg hg hg',
        Conv.integrand,Real.rpow_one,row45,real_inner_smul_right]
      simp only [changes,sub_mul]
    simp only [integrand45,Tail.window,if_neg hs,Pi.sub_apply,inner_zero_right,sub_zero]
  filter_upwards [ei,ea,eb,walsh_local_sub W pa pb pI eq la lb lI T] with z hi ha hb he
  rw [hi,ha T,hb T,he,mul_sub]

end SHEUnified.PairFive.Separate.Absolute.L56

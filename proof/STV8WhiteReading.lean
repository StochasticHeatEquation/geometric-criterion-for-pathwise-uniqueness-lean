import STV8WhiteStates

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
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 820
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ ν : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E} {M : ℝ≥0 → Ω → ℝ}


open Unified.Theory11.Merge43
variable {T r : ℝ≥0} {c w : ScalarField Ω} {L : ℝ} 

/-- The only scalar identity used from the unrestricted physical pair.
Both sides use the elapsed white noise and the masked start. -/
def FreeScalar (W : WhiteNoise P F) (p : Trial P F q H a K A h)
    (ν : Ω → FiniteMeasure ℝ) (M : ℝ≥0 → Ω → ℝ) (c w : ScalarField Ω) : Prop :=
  ∀ r ≤ 2-p.t, ∃ I, WhiteRead45 (Shift.white W p.t) (freeTest45 r c w) I ∧
    M r =ᵐ[P] freePath45 ν I r

theorem reading
    (known : Measurable[F p.t] ν)
    (pc : PredictableField (laterF F p.t) c) (hL : 0 ≤ L) (hc : ∀ s z y, ‖c s z y‖ ≤ L)
    (h : actual_prefix (Shift.white W p.t) (2-p.t) (spatialDomain none) (stableHeat none)
      (onD (spatialDomain none) c) w
      (white_start full_line ν (noneInserted (laterF F p.t))))
    (root : Root45 P 2 (2-p.t) c w)
    (mass : FreeScalar W p ν M c w) :
    Nonempty (FreeReading W p ν M) := by
  have hν : Measurable[laterF F p.t 0] ν := by
    unfold laterF
    rwa [Shift.const,add_zero]
  obtain ⟨Y,hy⟩ := actual_states (Shift.white W p.t) pc hL hc hν h
  have fm := white_free_mass45 pc hL hc hy h.1
  refine ⟨⟨c,w,Y,L,pc,hL,hc,hy,h,root,?_⟩⟩
  intro r hr
  obtain ⟨I,hi,eq⟩ := mass r hr
  have hz : I 0 =ᵐ[P] 0 := by
    obtain ⟨p',l,rfl⟩ := hi
    simp [(localIntegral_spec (Shift.white W p.t) p' l).2.1]
    exact EventuallyEq.rfl
  have fm' : FreeMass45 P (WhiteRead45 (Shift.white W p.t)) r c w ν Y :=
    fun s hs => fm s (hs.trans hr)
  exact eq.trans (fm'.version (white_local45 (Shift.white W p.t)) hi hz le_rfl).symm

end SHEUnified.PairFive.Separate.Absolute.L56
#print axioms SHEUnified.PairFive.Separate.Absolute.L56.reading

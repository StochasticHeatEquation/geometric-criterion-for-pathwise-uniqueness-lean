import L43.MixedMass
import KilledReviewEntry45

/-! For empty tables the full-line positivity required for the first
stage follows from a single zero-source comparison. No second version of
the multiplier and no moment condition on the full-line start are used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Merge43
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure
open scoped Unified.Conv
set_option maxHeartbeats 850000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ScalarField Ω} {T t : ℝ≥0} {L : ℝ}
    {ξ ν : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {I : ℝ × ℝ} {W : WhiteNoise P F} {R : Noise45 Ω}
    [F.IsComplete P] [F.IsRightContinuous]

variable (D : MarkedPRM a P F) (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (hc : Multiplier F U c L)

include hu hb hc in
theorem free_prior (hy : Measurable[F 0] ν) (ord : ZeroOrder D I T U c) :
    FreePrior D T U c ν (noneInserted F) := by
  have data : PairData F P I T 0 ν 0 0 := zero_left I hy White43.density_zero
    White43.square_zero (ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl)
  have h := finite_zero D hu hb hc data ord
  obtain ⟨hs,_⟩ := solutions D hu hb hc data
  intro i k j b he
  obtain ⟨w,hw⟩ := hs _ _ (lower_pos j) (lower_lt i j)
  have hf : Band D freeHeat T U (lower j) (i+1 : ℝ) c b (startFlow ν + sourceFlow 0) := by
    have heq : startFlow ν + sourceFlow (0 : Emission Ω) =
        beforeInput ((noneInserted F).limit k) (startFlow ν) impulseFlow := by
      funext ω p
      simp [sourceFlow,beforeInput,Finset.univ_eq_empty]
    rw [heq]
    exact he
  obtain ⟨ho,hr⟩ := h _ _ (lower_pos j) (lower_lt i j) w b hw hf
  refine ⟨ho.mono fun _ hw => hw.mono fun _ e => e.1.trans e.2,?_⟩
  intro S hS E hE
  have hz : priorStart S (heatTest S) ν ((noneInserted F).limit k) (oneSet E) =
      startRead ν (heatTest S (oneSet E)) + sourceRead S (heatTest S (oneSet E)) 0 := by
    funext ω
    simp [priorStart,sourceRead,Finset.univ_eq_empty]
  rw [hz]
  filter_upwards [hr S hS E hE] with ω hw using hw.1.trans hw.2

include hu hb hc in
theorem positive (hy : Measurable[F 0] ν) (hn : ∀ s ω y, 0 ≤ c s ω y)
    (ord : ZeroOrder D I T U c) : ∃ v Y, StableEvolution D none T c v ν .empty Y := by
  have ho := free_prior D hu hb hc hy ord
  have hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0) := by
    filter_upwards with ω
    filter_upwards with p
    exact ⟨hn _ _ _,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc.bound p.1 ω p.2),
      hc.supp _ _ _⟩
  let I := noneInserted F
  obtain ⟨H,h⟩ := free_insert_caps_without_moments D hu hb hc I hy T
  have hp := fun i => free_release D hu hb hc I hy i (h i) ho
  have hs (S : ℝ≥0) (hS : S ≤ T) : ∃ N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D S U c H N (heatTest S) (insertStart S (heatTest S) ν I) := by
    have hpos : PositiveBands D T S U c H (insertStart S (heatTest S) ν I) := by
      intro i
      obtain ⟨g,hg,hg'⟩ := (hp i).2 S hS
      exact ⟨lower,g,lower_pos,lower_zero,hg,hg'⟩
    obtain ⟨N,_,hN⟩ := free_caps D hu hb hc hS (known_insert (regular_heat S) I S hy) hpos
    exact ⟨N,hN⟩
  have e : SameCoefficient P T U c U c := ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  obtain ⟨v,_,Y,_,hY,_⟩ := stable_pair_of_version D hu hb none hc.pred hc.nonneg hbound hc.pred e
    hy hy (.inserted .empty I) (.inserted .empty I) (H := H) (K := H)
    (fun i => (h i).1) (fun i => (h i).1) (fun i => (hp i).1) (by
      intro S hS
      obtain ⟨N,hN⟩ := hs S hS
      exact ⟨N,N,hN,hN,fun _ => ae_of_all _ fun _ => le_rfl⟩)
  exact ⟨v,Y,Restart43.no_table D hY⟩

end Unified.Theory11.Merge43
#print axioms Unified.Theory11.Merge43.free_prior
#print axioms Unified.Theory11.Merge43.positive

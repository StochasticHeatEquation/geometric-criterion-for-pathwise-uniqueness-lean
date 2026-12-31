import DS5GateMarkedAtom09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}

structure Raise (D : MarkedPRM i P F) (ε : ℝ) (θ : Ω → Ω) : Prop where
  map : QuasiMeasurePreserving θ P P
  causal : ∀ t, Measurable[F t,F t] θ
  past : Past P F θ (branch D ε) (τ D (markBox i ε))
  fixed : ∀ᵐ z ∂P, z ∉ branch D ε → θ z = z
  mark : Change D θ (branch D ε) (τ D (markBox i ε)) (loc D (markBox i ε))
    (old D (markBox i ε)) (output D ε)

def markGap (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) (θ : Ω → Ω) :=
  fun (s : ℝ≥0) (z : Ω) (y : ℝ) =>
    Edited.coeff A ξ γ y (u s (θ z) y) - Edited.coeff A ξ γ y (u s z y)

theorem mark_test {φ : ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (test A ξ γ u φ) I)
    (hj : Compensated D (test A ξ γ (fun s z => u s (θ z)) φ) J) :
    Compensated D (testedMark (markGap A ξ γ u θ) (fun q => φ q.2))
      (fun t z => ((J-I) (min 1 t) z - (J-I) 0 z)) := by
  have d := hj.sub hi
  have h := (d.after 0).sub (d.after 1)
  convert h using 1
  · funext z
    by_cases ht : 1 < z.2.1
    · have h₀ := zero_lt_one.trans ht
      simp [testedMark,markedSlice,indicator,futureSet,ht,h₀,not_le.mpr ht]
    by_cases h₀ : 0 < z.2.1
    · simp [testedMark,markedSlice,testedCoeff,indicator,futureSet,ht,h₀,le_of_not_gt ht,
        markGap,test,mul_sub,sub_mul]
    simp [testedMark,markedSlice,indicator,futureSet,ht,h₀]
  · ext t z
    simp only [Pi.sub_apply,min_eq_left (show (0:ℝ≥0) ≤ t from bot_le)]
    ring

theorem marked_weak (reg : Fixed i.val) (he : 0 < ε) (ha : spaceBox ⊆ reg.A)
    (sol : MarkedRandom D reg γ g X u) (sh : Raise D ε θ) :
    WeakSigned D (markGap reg.A reg.ξ γ u θ) (fun t z => X t (θ z)) X
      (atomic D ε reg.ξ γ u) := by
  let := Stamp.state_polish
  have hn : 0 ≤ γ :=
    (div_nonneg zero_le_one (zero_lt_one.trans i.property.1).le).trans sol.range.1
  have init := unchanged_input (sol.data.adapted 0) sh.past
    (sh.mark.mono fun _ h hx => (h.2 hx).1) sh.fixed
  intro φ hφ
  obtain ⟨I,hi,eq⟩ := sol.equation φ hφ
  rw [Fixed.scheme,Edited.original_field reg.pos hn reg.interval reg.bounded reg.full u φ] at hi
  obtain ⟨J,hj,stepJ⟩ := regular_test sh.map sh.causal sh.past sh.mark hi
  refine ⟨_,mark_test hi hj,?_⟩
  filter_upwards [eq,sh.map.ae eq,init,stepJ,actual_impulse D he reg.pos hn sol.range.2.le ha u]
    with z hx hy h₀ hr hs t ht
  have e (v : ℝ≥0) : pair (X v (θ z)) φ - pair (X v z) φ =
      (pair (g (θ z)) φ - pair (g z) φ) +
      1/2 * (∫ s in Ioc (0:ℝ) (v:ℝ), drift X φ (θ z) s - drift X φ z s) +
      (J-I) v z + sourceTest (atomic D ε reg.ξ γ u) (block 0 v φ) z := by
    obtain ⟨_,_,ia,ea⟩ := hx.2 v
    obtain ⟨_,_,ib,eb⟩ := hy.2 v
    rw [ea,eb,hr v,integral_sub ib ia,hs φ v,Pi.sub_apply,Pi.sub_apply]
    ring
  have e₀ := e 0
  have h0 : block 0 0 φ = 0 := by funext q; simp [block]
  rw [h₀,sub_self,h0] at e₀
  simp only [NNReal.coe_zero,Ioc_self,setIntegral_empty,mul_zero,add_zero,
    sourceTest,Pi.zero_apply,integral_zero] at e₀
  change pair (X t (θ z)) φ - pair (X t z) φ =
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), drift X φ (θ z) s - drift X φ z s) +
      ((J-I) (min 1 t) z - (J-I) 0 z) +
      sourceTest (atomic D ε reg.ξ γ u) (block 0 t φ) z
  rw [min_eq_right ht,e t]
  linear_combination -e₀

#print axioms mark_test
#print axioms marked_weak
end DS5.Gate09

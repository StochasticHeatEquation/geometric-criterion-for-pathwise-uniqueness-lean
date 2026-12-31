import SHEUnified.WhiteEnvelope
import Unified.Theory01.WhiteSuccessTransfer
import Unified.Theory01.WhiteZoomAccess
import Unified.Theory05.WalshApplication
import Unified.Local16.WhiteExpTest
import Unified.Local16.WhiteStripMoment

/-! The same shifted noise is used in the exponential-test identity and in
all three expectation bounds. The choice of cutoff, time range and success
probability is independent of the stochastic basis and of the test family. -/
open MeasureTheory ProbabilityTheory Set SheTheorem Unified
open Unified.Theory01.WhiteSuccess Unified.Theory08.WhiteStrip
open scoped NNReal ContDiff BoundedContinuousFunction

namespace SHEUnified.WhiteControl

theorem shiftedError {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete Q]
    {V : WhiteNoise Q F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {A f : ℝ → ℝ} {T : ℝ≥0} {γ N D K H C q R : ℝ}
    (meas : Measurable (Function.uncurry (Local16.whitePhi T A f)))
    (smooth : ∀ s, ContDiff ℝ ∞ (Local16.whitePhi T A f s))
    (formula : Local16.WhiteFormula V γ μ X u A N T D K H C f)
    (est : ∀ φ : Mild.Family, Envelope D (Local16.Control.jetCost K H C) T φ →
      Estimates V X u A φ T γ q N R) :
    Integrable (err A μ X T f) Q ∧
      (∫ w, err A μ X T f w ∂Q) ≤
        R * ((T:ℝ) + (T:ℝ)^((1-γ)/2) + N^(1-q) * (T:ℝ)^(-q/2)) := by
  let φ := Local16.whitePhi T A f
  obtain ⟨jet,ph,lh,identity⟩ := formula
  obtain ⟨lap,bound⟩ := stripEnvelope φ meas smooth jet
  obtain ⟨_,_,_,_,_,cost⟩ := est φ ⟨meas,lap,bound⟩
  let r := fun w => laplace X T φ w - missed A T φ u N w +
    Real.sqrt 2 * localIntegral V ph lh T w
  exact absoluteError (X := X T) (μ := μ) (A := A) (f := f) (r := r)
    (identity.mono fun _ h => h.2.2) cost

theorem whiteControl {γ : ℝ} (hg : 1/2 ≤ γ ∧ γ < 1) :
    Theory01.WhiteShortControl γ := by
  intro D hd M hm S hs K H hk hh n C hc η he
  have hq : (3/2 : ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  have hD : 0 < D := by rcases hd with rfl | rfl <;> norm_num
  obtain ⟨R,hR,strip⟩ := Local16.white_strip_estimates.{0}
    (K := K) (B := Local16.Control.jetCost K H C) (M := M) hd hg hq hs
  obtain ⟨δ₀,h₀,schedule⟩ :=
    Theory01.white_success_transfer.{0} hd hm hk hR.le hs hg hq n he
  refine ⟨δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨hu,N,p,hn,hp,_,pass⟩ := schedule δ hδ
  let T := δ.toNNReal
  have dt : (T:ℝ) = δ := Real.coe_toNNReal _ hδ.1.le
  have ht : T ∈ Ioo (0:ℝ≥0) 1 := by
    constructor
    · exact NNReal.coe_pos.mp (dt.symm ▸ hδ.1)
    · exact NNReal.coe_lt_coe.mp (by rw [dt,NNReal.coe_one]; exact hu)
  refine ⟨p,hp,?_⟩
  intro Ω m P pr F ic rc W μ X u _ hμ sol A f ca support ba da dda cf bound
  obtain ⟨a,g,ea,na,eg,_⟩ :=
    boundedData hD hc ca.continuous ba (fun i => (cf i).continuous) bound
  have ef : (fun i => ⇑(g i)) = f := funext eg
  subst A
  subst f
  have sc := Theory05.Walsh.scalar W
  have reg : Theory05.Walsh.ContinuousEnergy F P := Theory05.Walsh.regular
  refine pass W sc reg sol hμ a support na g ?_
  let Q := tilted W sol a (compact hs support) N T
  obtain ⟨pQ,ac,_,cq,_,V,hV,est⟩ :=
    strip W sc reg sol hμ a support na T N ht hn
  letI : IsProbabilityMeasure Q := pQ
  letI : F.IsComplete Q := cq
  intro i
  have hcpt : HasCompactSupport (⇑a) := compact hs support
  have form := Local16.white_exponential_test_of_shift (V := V) sol reg ac hV
    ht.1 hd ca hcpt ba hh da dda (cf i) hc (bound i)
  obtain ⟨⟨_,smooth⟩,_⟩ :=
    Local16.white_profile ht.1 hd ca hcpt ba hh da dda (cf i) hc (bound i)
  have result := shiftedError (q := (3/2:ℝ)) (R := R)
    smooth.measurable smooth.smooth form est
  refine ⟨result.1, result.2.trans_eq ?_⟩
  rw [dt]

end SHEUnified.WhiteControl

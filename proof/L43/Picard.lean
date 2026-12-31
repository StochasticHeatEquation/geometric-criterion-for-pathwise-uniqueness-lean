import L43.Fixed
import L43.Locality
import SHEUnified.R2.HorizonRestriction

/-! The fixed point at T is a solution at every deterministic prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ : ℝ} {g : ScalarField Ω}

include hc in
theorem prefixes (hA : RestrictsHeat A) (hd : 0 ≤ δ) (hf : FieldL2 P F T u)
    (he : AtTime (op D hu hb hm hd T) A c u G) :
    BandEquation D A T U δ M c u G := by
  have hs : Square P T univ u := to_square (show Pred F u from hf.pred) hf.mem
  let X := (raw D hu hm hd T).vector (drive A T c u)
  have hx : Jump Conv.basis D (drive A T c u) 0 T (bandSet U (Ioc δ M)) X :=
    raw_jump D hu hm A hd hf hc
  intro S hS
  obtain ⟨Y,hy,hj⟩ := jump_prefix D hu hb measurableSet_Ioc hA hS hc hf.pred hs hx
  refine ⟨Y,hy,?_⟩
  filter_upwards [he,hj,drift_prefix a hu hb hA hS hc hf.pred hs M] with ω hw hj' h1
  have e : past S (X T ω - vectorDrift a T U M (drive A T c u) ω) =
      Y S ω - vectorDrift a S U M (drive A S c u) ω := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,
      inner_sub_right,inner_sub_right,past_inner,past_inner,hj',h1]
  filter_upwards [ae_mono (prefix_measure_le hS) hw,prefix_representative e] with p h2 h3
  exact h2.trans (congrArg (G ω p + ·) h3)

def Solves (D : MarkedPRM a P F) (A : Heat) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ScalarField Ω) (G : Ω → ℝ × ℝ → ℝ) :=
  PredictableField F u ∧ Square P T univ u ∧ BandEquation D A T U δ M c u G

include hu hb hm hc in
theorem picard (hA : RestrictsHeat A) (hd : 0 ≤ δ)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞)
    (hg : ∀ᵐ ω ∂P, slice g ω =ᵐ[Clock.spaceTime T] G ω) :
    ∃ u : ScalarField Ω, Solves D A T U δ M c u G ∧ energy P T 0 u ≠ ∞ := by
  obtain ⟨η,hη,hr⟩ := half_rate (capCost a M T U).toNNReal L
  rw [← op_rate D hu hb hm hd T] at hr
  obtain ⟨u,h,hu',e⟩ := fixed A hc _ (op_adapted D hu hb hm hd T) hη hr hp hf
  refine ⟨u,⟨h.pred,to_square (show Pred F u from h.pred) h.mem,
    prefixes D hu hb hm A hc hA hd h ?_⟩,hu'⟩
  filter_upwards [e,hg] with ω h1 h2
  filter_upwards [h1,h2] with p h3 h4
  exact h3.trans (congrArg (· + _) h4)

include hu hb hm hc in
theorem killed_band_picard (V : Theory10.Window) (hd : 0 ≤ δ)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞) :
    ∃ u : ScalarField Ω, Solves D (V.pathDensity Wiener Wiener_brownian).heat T U δ M c u
      (slice g) ∧ energy P T 0 u ≠ ∞ :=
  picard D hu hb hm _ hc (window_heat_restricts V Wiener Wiener_brownian)
    hd hp hf (ae_of_all _ fun _ => EventuallyEq.rfl)

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.picard
#print axioms Unified.Theory11.BandClosure.killed_band_picard

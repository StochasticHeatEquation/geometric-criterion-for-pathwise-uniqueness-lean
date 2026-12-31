import L43.Parametric
import L43.RowOrder

/-! The physical space-time heat convolution represents the spatial L²
Duhamel integral of the adapted density at every positive prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}
open OrderChain.Analytic (domProof)

def action (hO : ValidDomain O) (w : Plane → ℝ) (p : Plane) :=
  ∫ z, (analyticRows O hO).kernel p z * w z ∂Clock.spaceTime p.1.toNNReal

theorem shorter (ht : t ≤ T) : Clock.spaceTime t ≤ Clock.spaceTime T := by
  rw [spaceTime_eq,spaceTime_eq]
  exact Measure.restrict_mono (preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))) le_rfl

theorem heat_pair (hO : ValidDomain O) {w : Plane → ℝ} {x : ℝ → H}
    (hm : Measurable w) (hw : MemLp w 2 (Clock.spaceTime T))
    (hx : Measurable x) (hx' : MemLp x 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))))
    (he : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(x s) =ᵐ[volume] fun z => w (s,z))
    (ht : t ≤ T) (hp : 0 < t) :
    ⇑(Spatial.source (domProof O hO) 0 t x) =ᵐ[volume] fun z => action hO w (t,z) := by
  let R := analyticRows O hO
  let V := fun p : Plane => ∫ y : ℝ, R.kernel (t,p.2) (p.1,y) * w (p.1,y)
  have ha : Measurable (fun p : Plane × ℝ =>
      R.kernel (t,p.1.2) (p.1.1,p.2) * w (p.1.1,p.2)) :=
    (R.meas.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd))).mul
      (hm.comp (measurable_fst.fst.prodMk measurable_snd))
  have hV : Measurable V :=
    (ha.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have hl := OrderChain.StabilityB.time_le ht
  have hi := Spatial.source_mem (domProof O hO) hx (hx'.mono_measure hl)
  have hv : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)),
      (fun z => V (s,z)) =ᵐ[volume] Spatial.heat (domProof O hO) s.toNNReal (t:ℝ).toNNReal (x s) := by
    filter_upwards [ae_mono hl he,time_lt t,ae_restrict_mem measurableSet_Ioc] with s hs hu hs'
    rw [Real.toNNReal_coe]
    filter_upwards [Analytic.formula hO hu (x s)] with z hz
    refine Eq.trans ?_ hz.symm
    unfold V
    apply integral_congr_ae
    filter_upwards [hs] with y hy
    rw [hy,Real.coe_toNNReal _ hs'.1.le]
    rfl
  apply EventuallyEq.trans (integrate_rows hi hV hv).symm
  filter_upwards with z
  have hpos : 0 < ((t:ℝ),z).1 := NNReal.coe_pos.mpr hp
  have hi' := ((backward_mem (stableHeat O) ((t:ℝ),z)).ae_eq (R.read _ hpos).symm)
  simp only [Real.toNNReal_coe] at hi'
  have hI := hi'.integrable_mul (hw.mono_measure (shorter ht))
  unfold action
  rw [Real.toNNReal_coe,Clock.spaceTime]
  exact (integral_prod _ hI).symm

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.heat_pair

import L43L17.Direct
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Local16.ClockRoot
open scoped Classical

/-- The upper (edited) or lower (original) field after the exit, zero off the actual cut. -/
def post (S : Set Ω) (θ : Ω → Ω) (l : ℝ≥0) (U : Paths.Field Ω) : Paths.Field Ω :=
  fun t z y => if z ∈ S then U (l+t) (θ z) y else 0

omit m in
theorem post_amp {l : ℝ≥0} (reg : Fixed a) (γ : ℝ) (U : Paths.Field Ω) :
    amplitude reg.scheme γ (post S θ l U) = post S θ l (amplitude reg.scheme γ U) := by
  funext t z y
  by_cases hz : z ∈ S <;> simp [post,hz,amplitude,Fixed.scheme]

omit m in
theorem post_cost {l : ℝ≥0} (a : ℝ) (T : ℝ≥0) (U : Paths.Field Ω)
    {z : Ω} (hz : z ∈ S) :
    cost45 a T (scalar (post S θ l U)) z ≤ Tail.clock a 0 (l+T) (scalar U) (θ z) := by
  let f := fun s : ℝ => ∫⁻ y, ‖scalar U s.toNNReal (θ z) y‖ₑ ^ a
  rw [cost_real45]
  change _ ≤ ∫⁻ s in Ioc (0:ℝ) (↑(l+T):ℝ), f s
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc (l.coe_nonneg) le_rfl))
  let e := fun x : ℝ => (l:ℝ)+x
  have he : MeasurePreserving e volume volume := measurePreserving_add_left _ _
  have em : MeasurableEmbedding e := (Homeomorph.addLeft (l:ℝ)).measurableEmbedding
  conv_rhs => rw [← he.map_eq,em.restrict_map,em.lintegral_map]
  have hx : e ⁻¹' Ioc (l:ℝ) (↑(l+T):ℝ) = Ioc (0:ℝ) T := by ext x; simp [e]
  rw [hx]
  apply le_of_eq
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hu => ?_
  simp [scalar,post,hz,f,e,Real.toNNReal_add l.coe_nonneg hu.1.le]

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem post_root (h : Transport P S θ) (hs : MeasurableSet S)
    (ha : 0 < a) (hu : Paths.PredictableField F.predictable U₀)
    (he : RegularizedBounds.RootMoment P a U₀) (l T : ℝ≥0) :
    (∫⁻ z, cost45 a T (scalar (post S θ l U₀)) z ^ (1/a) ∂P) < ∞ := by
  let f := RegularizedBounds.root a U₀ (l+T)
  have mf : Measurable f := ((accrued_past hu a (l+T)).mono (F.le _) le_rfl).pow_const (1/a:ℝ)
  obtain ⟨A,hA⟩ := h.dom
  have hi : (∫⁻ z, S.indicator (f ∘ θ) z ∂P) < ∞ := by
    rw [lintegral_indicator hs]
    change (∫⁻ z in S, f (θ z) ∂P) < ∞
    rw [← lintegral_map' mf.aemeasurable h.meas]
    apply lt_of_le_of_lt (lintegral_mono' hA (le_refl f))
    rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (he _)
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hi
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    have le := post_cost (l:=l) (θ:=θ) a T U₀ hz
    rw [tail_clock hu] at le
    exact ENNReal.rpow_le_rpow le (by positivity)
  · rw [indicator_of_notMem hz]
    simp [cost45,scalar,post,hz,ENNReal.zero_rpow_of_pos ha]
    exact ha

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cost_mono (ha : 0 ≤ a)
    (h : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ, 0 ≤ u x.1 z x.2 ∧ u x.1 z x.2 ≤ b x.1 z x.2) :
    ∀ᵐ z ∂P, cost45 a T u z ≤ cost45 a T b z := by
  let μ := (volume : Measure ℝ).comap NNReal.toReal
  have e : box T univ = (μ.restrict (Ioc 0 T)).prod volume := by
    simpa only [Unified.Theory10.box,timeSpace,μ,Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ)) (Ioc 0 T) univ).symm
  filter_upwards [h] with z hz
  rw [e] at hz
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hz] with x hx
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  apply ENNReal.rpow_le_rpow _ ha
  rw [Real.eNorm_of_nonneg hy.1, Real.eNorm_of_nonneg (hy.1.trans hy.2)]
  exact ENNReal.ofReal_le_ofReal hy.2

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem root_of_bound (ha : 0 < a)
    (h : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ,
      0 ≤ d x.1 z x.2 * u x.1 z x.2 ∧ d x.1 z x.2 * u x.1 z x.2 ≤ b x.1 z x.2)
    (hi : (∫⁻ z, cost45 a T b z ^ (1/a) ∂P) < ∞) :
    Root45 P a T d u := by
  apply lt_of_le_of_lt _ hi
  refine lintegral_mono_ae ?_
  filter_upwards [cost_mono (u:=coef45 d u) ha.le h] with z hz
  exact ENNReal.rpow_le_rpow hz (by positivity)

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem true_energy {B : ℝ≥0} (en : RegularizedBounds.Energy P a γ U₀ U₁ B) :
    RegularizedBounds.RootMoment P a U₁ := by
  intro t
  simp_rw [← RegularizedBounds.physical_root_eq]
  exact lt_of_le_of_lt (le_trans le_add_self (en.bound t))
    (lt_top_iff_ne_top.mpr (en.finite t))

end DS5.RealRows.Same43

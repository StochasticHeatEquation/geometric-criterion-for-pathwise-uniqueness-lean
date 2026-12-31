import DF5R3Observables
import HeatMean

/-! The only input for integrability of the 401h affinity is the first
mass moment. No short-time spectral estimate is used. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Decode CriticalGeometry
variable {Ω U : Type*} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {K : Kernel (Mark.View A) (PairFull U)} [IsMarkovKernel K]
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {γ k h s x α ρ : ℝ}
    {μ ν : FiniteMeasure ℝ} {Φ : FiniteMeasure ℝ → ℝ}


theorem conditional_integrable {Z : Ω → PairFull U}
    (ha : A ≤ m) (hz : Measurable Z) (hc : HasCondDistrib Z (Mark.see A) K P)
    {test : PairFull U → ℝ} (ht : Measurable test) (hi : Integrable (test ∘ Z) P) :
    ∀ᵐ ω ∂P, Integrable test (K (Mark.see A ω)) := by
  have hm := Mark.see_meas ha
  have hv := ht.comp hz
  have eq := (hasCondDistrib_iff_condDistrib_ae_eq hm.aemeasurable
    hv.aemeasurable).mp (hc.comp_left ht)
  have hs : Integrable (Prod.snd : Mark.View A × ℝ → ℝ)
      (P.map (fun ω => (Mark.see A ω,test (Z ω)))) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable (hm.prodMk hv).aemeasurable).mpr hi
  have hj := hs.condDistrib_ae hm.aemeasurable hv.aemeasurable
  filter_upwards [hj,ae_of_ae_map hm.aemeasurable eq] with ω hj' he
  rw [he,Kernel.map_apply _ ht] at hj'
  exact (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable ht.aemeasurable).mp hj'

theorem wide_mass (ξ : FiniteMeasure ℝ) : wide 128 ξ ≤ 1 + heatMoment ξ 128 := by
  let a := heatMoment ξ 128
  let b := heatMoment ξ 1
  have ha : 0 ≤ a := heatMomentNonneg _ _
  have hb : 0 ≤ b := heatMomentNonneg _ _
  change a^(1/4:ℝ) * (1+b)^(-8:ℝ) ≤ 1+a
  have hu : (1+b)^(-8:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1+b by linarith) (by norm_num : (-8:ℝ) ≤ 0)
  refine (mul_le_of_le_one_right (Real.rpow_nonneg ha _) hu).trans ?_
  refine (Real.rpow_le_rpow ha (show a ≤ 1+a by linarith)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1+a by linarith) (by norm_num : (1/4:ℝ) ≤ 1)

theorem zoom_mass_int (px : Paths.PathData P F α μ X u) (mx : massInput P μ X)
    (mΦ : Measurable Φ) (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (hh : 0 < h) (hs : 400*h < s) (k x : ℝ) :
    Integrable (atZoom Φ X k h (s+2*h) x) P := by
  have hm := zoomApply ((px.adapted (s+2*h-h).toNNReal).mono (F.le _) le_rfl) mΦ h k x
  have hi := evolvedInt px mx (a:=s+2*h-h) (by linarith)
    (show (0:ℝ) < h*128 by positivity) x
  refine ((integrable_const (1:ℝ)).add (hi.const_mul (h^(-k)))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  let ξ := X (s+2*h-h).toNNReal ω
  have he : heatMoment (zoomState ξ h k x) 128 =
      h^(-k) * HeatStart.evolve ξ (h*128) x := by
    have e := heatZoom ξ hh (by norm_num : (0:ℝ)<128) k x 0
    simp only [zero_sub,heatKernel_neg,mul_zero,add_zero] at e
    exact e
  change ‖Φ (zoomState ξ h k x)‖ ≤ 1 + h^(-k) * HeatStart.evolve ξ (h*128) x
  rw [Real.norm_of_nonneg (dom _).1,← he]
  exact (dom _).2.trans (wide_mass _)

def affinityRead (Φ : FiniteMeasure ℝ → ℝ) (k h x : ℝ) (p : PairState) :=
  Real.sqrt (Φ (zoomState p.1 h k x) * Φ (zoomState p.2 h k x))

def affinityTest {U : Type*} (Φ : FiniteMeasure ℝ → ℝ) (k h x : ℝ) : PairFull U → ℝ :=
  affinityRead Φ k h x ∘ atPair (401*h).toNNReal

theorem affinity_meas (mΦ : Measurable Φ) (k h x : ℝ) :
    Measurable (affinityTest (U:=U) Φ k h x) := by
  have a : Measurable (affinityRead Φ k h x) := Real.continuous_sqrt.measurable.comp
    ((zoomApply measurable_fst mΦ h k x).mul (zoomApply measurable_snd mΦ h k x))
  exact a.comp (atPair_meas _)

theorem affinity_int (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α ν Y v)
    (mx : massInput P μ X) (my : massInput P ν Y)
    (mΦ : Measurable Φ) (dom : ∀ ξ, 0 ≤ Φ ξ ∧ Φ ξ ≤ wide 128 ξ)
    (hh : 0 < h) (hs : 400*h < s) (k x : ℝ) :
    Integrable (fun ω => Real.sqrt (atZoom Φ X k h (s+2*h) x ω * atZoom Φ Y k h (s+2*h) x ω)) P := by
  have ix := zoom_mass_int px mx mΦ dom hh hs k x
  have iy := zoom_mass_int py my mΦ dom hh hs k x
  refine (ix.add iy).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    (ix.aestronglyMeasurable.mul iy.aestronglyMeasurable)) ?_
  filter_upwards [zoomNonneg (P:=P) dom X k h (s+2*h) x,zoomNonneg (P:=P) dom Y k h (s+2*h) x]
    with ω a b
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply]
  simp only [Pi.zero_apply] at a b
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg a b,by nlinarith [mul_nonneg a b]⟩

abbrev baseTime (s h : ℝ) := (s-400*h).toNNReal
abbrev cutPath (s h : ℝ) (X : Paths.Process Ω) := Shift.path (fun _ => baseTime s h) X
abbrev cutField (s h : ℝ) (u : Paths.Field Ω) := Shift.density (fun _ => baseTime s h) u

theorem affinity_shift (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (g : Ω → U)
    (Φ : FiniteMeasure ℝ → ℝ) (hh : 0 < h) (hs : 400*h < s) (k x : ℝ) :
    affinityTest Φ k h x ∘ pack (cutPath s h X) (cutPath s h Y)
      (cutField s h u) (cutField s h v) g =
      fun ω => Real.sqrt (atZoom Φ X k h (s+2*h) x ω * atZoom Φ Y k h (s+2*h) x ω) := by
  have eq : baseTime s h + (401*h).toNNReal = (s+2*h-h).toNNReal := by
    rw [baseTime,← Real.toNNReal_add (by linarith : 0 ≤ s-400*h) (by positivity : 0 ≤ 401*h)]
    ring_nf
  funext ω
  simp only [Function.comp_apply,affinityTest,affinityRead,atPair,pack,full,cutPath,Shift.path,
    atZoom,eq]

theorem band_shift (u v : Paths.Field Ω) (hh : 0 < h) (hs : 400*h < s) (γ k x : ℝ) (n : ℕ) :
    band (cutField s h u) (cutField s h v) γ k h (400*h) x n = band u v γ k h s x n := by
  funext ω
  apply integral_congr_ae
  have e : ∀ᵐ p ∂slab, p.1 ∈ Icc 0 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := slabTime) (ν := (volume : Measure ℝ))).ae
      (show ∀ᵐ r ∂slabTime, r ∈ Icc 0 1 from ae_restrict_mem measurableSet_Icc)
  filter_upwards [ae_restrict_of_ae e] with p hp
  have hz : baseTime s h + (400*h+h*p.1).toNNReal = (s+h*p.1).toNNReal := by
    rw [baseTime,← Real.toNNReal_add (by linarith : 0 ≤ s-400*h)
      (add_nonneg (by positivity : 0 ≤ 400*h) (mul_nonneg hh.le hp.1))]
    ring_nf
  simp only [cappedDifference,zoomHeight,CriticalGeometry.height,cutField,Shift.density,hz]

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.conditional_integrable
#print axioms SHEUnified.Group11.Fibre.DF5.conditional_integrable
#check @SHEUnified.Group11.Fibre.DF5.wide_mass
#print axioms SHEUnified.Group11.Fibre.DF5.wide_mass
#check @SHEUnified.Group11.Fibre.DF5.zoom_mass_int
#print axioms SHEUnified.Group11.Fibre.DF5.zoom_mass_int
#check @SHEUnified.Group11.Fibre.DF5.affinity_meas
#print axioms SHEUnified.Group11.Fibre.DF5.affinity_meas
#check @SHEUnified.Group11.Fibre.DF5.affinity_int
#print axioms SHEUnified.Group11.Fibre.DF5.affinity_int
#check @SHEUnified.Group11.Fibre.DF5.affinity_shift
#print axioms SHEUnified.Group11.Fibre.DF5.affinity_shift
#check @SHEUnified.Group11.Fibre.DF5.band_shift
#print axioms SHEUnified.Group11.Fibre.DF5.band_shift

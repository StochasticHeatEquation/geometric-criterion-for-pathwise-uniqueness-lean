import DF5R3Restart
import ResidualClock
import Unified.Local20.WindowGeometry

/-! Real tests of the full joint kernel. The spatial field is recovered via
the predictable display of its space-time equivalence class. All integrals
of the capped difference are supported on compact bands. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 430000

open Decode CriticalGeometry
attribute [local instance] CriticalGeometry.slabTimeProb

variable {Ω U : Type*} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {K : Kernel (Mark.View A) (PairFull U)} [IsMarkovKernel K]
    {Z : Ω → PairFull U}

theorem conditional_read (ha : A ≤ m) (hz : Measurable Z)
    (hc : HasCondDistrib Z (Mark.see A) K P)
    {test : PairFull U → ℝ} (ht : Measurable test) (hi : Integrable (test ∘ Z) P) :
    P[test ∘ Z | A] =ᵐ[P] fun ω => ∫ z, test z ∂K (Mark.see A ω) := by
  have hm := Mark.see_meas ha
  have eq := (hasCondDistrib_iff_condDistrib_ae_eq hm.aemeasurable
    (ht.comp hz).aemeasurable).mp (hc.comp_left ht)
  have h := condExp_ae_eq_integral_condDistrib' hm hi
  rw [Mark.view_comap] at h
  filter_upwards [h,ae_of_ae_map hm.aemeasurable eq] with ω hω he
  rw [hω,he,Kernel.map_apply _ ht]
  exact integral_map ht.aemeasurable stronglyMeasurable_id.aestronglyMeasurable

def band {Ω : Type*} (u v : Paths.Field Ω) (γ k h l x : ℝ) (n : ℕ) :=
  bandIntegral (fun w => cappedDifference γ (zoomHeight u h k l x w)
    (zoomHeight v h k l x w)) n

variable {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {γ k h l x : ℝ}

theorem band_meas (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ k h l x : ℝ) (n : ℕ) :
    Measurable (band u v γ k h l x n) := by
  have : SFinite slab := by unfold slab; infer_instance
  have hu := zoomHeightMeasurable pu h k l x
  have hv := zoomHeightMeasurable pv h k l x
  exact (((measurable_const (a:=(1:ℝ))).min
    ((continuous_abs.measurable.comp (hu.sub hv)).pow_const γ)).stronglyMeasurable.integral_prod_right'
      (ν:=slab.restrict (compactBand n))).measurable

private theorem bounded_band {f : Ω → ℝ × ℝ → ℝ} (n : ℕ)
    (m : Measurable (Function.uncurry f))
    (r : ∀ ω p, f ω p ∈ Icc (0:ℝ) 1) :
    Integrable (bandIntegral f n) P := by
  have : SFinite slab := by unfold slab; infer_instance
  refine (integrable_const (slab.real (compactBand n))).mono'
    (m.stronglyMeasurable.integral_prod_right'
      (ν:=slab.restrict (compactBand n))).aestronglyMeasurable ?_
  filter_upwards with ω
  have hm : Measurable (f ω) := m.comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have h0 : 0 ≤ ∫ p in compactBand n, f ω p ∂slab :=
    integral_nonneg (fun p => (r ω p).1)
  rw [bandIntegral,Real.norm_of_nonneg h0]
  exact (compactIntegrable n hm (r ω)).2

theorem band_int (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (γ k h l x : ℝ) (n : ℕ) :
    Integrable (band u v γ k h l x n) P := by
  let f := fun ω => cappedDifference γ (zoomHeight u h k l x ω) (zoomHeight v h k l x ω)
  have m : Measurable (Function.uncurry f) :=
    measurable_const.min ((continuous_abs.measurable.comp
      ((zoomHeightMeasurable pu h k l x).sub (zoomHeightMeasurable pv h k l x))).pow_const γ)
  have r (ω p) : f ω p ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _),min_le_left _ _⟩
  exact bounded_band (P:=P) (f:=f) n m r

def firstClass {U : Type*} (p : PairFull U) := p.1.2.1
def lastClass {U : Type*} (p : PairFull U) := p.2.2.1

def bandTest {U : Type*} (γ k h l x : ℝ) (n : ℕ) : PairFull U → ℝ :=
  band (display firstClass) (display lastClass) γ k h l x n

theorem bandTest_meas (γ k h l x : ℝ) (n : ℕ) : Measurable (bandTest (U:=U) γ k h l x n) := by
  have a : Measurable (firstClass (U:=U)) := measurable_fst.snd.fst
  have b : Measurable (lastClass (U:=U)) := measurable_snd.snd.fst
  let G := pastFilter a ⊔ pastFilter b
  exact band_meas (display_pred (show pastFilter a ≤ G from le_sup_left))
    (display_pred (show pastFilter b ≤ G from le_sup_right)) γ k h l x n

variable [F.IsComplete P] [F.IsRightContinuous]

theorem zoom_display (pu : Paths.PredictableField F.predictable u) (hu : LocalField P u)
    (hh : 0 < h) (hl : 0 ≤ l) (k x : ℝ) :
    ∀ᵐ ω ∂P, zoomHeight (display (path u)) h k l x ω =ᵐ[slab] zoomHeight u h k l x ω := by
  obtain ⟨N,hN⟩ := exists_nat_gt (l+h)
  have sub : Local20.Window.physical h l ≤ Clock.spaceTime N :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hl
      (show l+h ≤ ((N:ℝ≥0):ℝ) by simpa using hN.le)) le_rfl) le_rfl
  filter_upwards [represent_box coords (limit_rep pu hu) pu N] with ω hw
  have eq : value (read (path u ω)) =ᵐ[Clock.spaceTime N] value (slices u ω) :=
    hw.mono fun _ hz => congrArg NNReal.toReal hz
  have he := (display_eq (path u) ω N).trans eq
  have hq := Local20.Window.coord_ac hh l x
  filter_upwards [hq.ae (ae_mono sub he)] with p hp
  exact congrArg (h ^ (-k) * ·) hp

theorem band_record (pu : Paths.PredictableField F.predictable u) (hu : LocalField P u)
    (pv : Paths.PredictableField F.predictable v) (hv : LocalField P v)
    (X Y : Paths.Process Ω) (g : Ω → U) (hh : 0 < h) (hl : 0 ≤ l) (γ k x : ℝ) (n : ℕ) :
    bandTest γ k h l x n ∘ pack X Y u v g =ᵐ[P] band u v γ k h l x n := by
  filter_upwards [zoom_display pu hu hh hl k x,zoom_display pv hv hh hl k x] with ω a b
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a,ae_restrict_of_ae b] with p hp hq
  change min 1 (|zoomHeight (display (path u)) h k l x ω p -
    zoomHeight (display (path v)) h k l x ω p|^γ) = _
  rw [hp,hq] <;> rfl

theorem band_conditional (ha : A ≤ m) (pu : Paths.PredictableField F.predictable u)
    (hu : LocalField P u) (pv : Paths.PredictableField F.predictable v) (hv : LocalField P v)
    {g : Ω → U} (hz : Measurable (pack X Y u v g))
    (hc : HasCondDistrib (pack X Y u v g) (Mark.see A) K P)
    (hh : 0 < h) (hl : 0 ≤ l) (γ k x : ℝ) (n : ℕ) :
    P[band u v γ k h l x n | A] =ᵐ[P]
      fun ω => ∫ z, bandTest γ k h l x n z ∂K (Mark.see A ω) := by
  have e := band_record pu hu pv hv X Y g hh hl γ k x n
  exact (condExp_congr_ae e.symm).trans
    (conditional_read ha hz hc (bandTest_meas γ k h l x n)
      ((band_int pu pv γ k h l x n).congr e.symm))

theorem band_on_fibre (pu : Paths.PredictableField F.predictable u) (hu : LocalField P u)
    (pv : Paths.PredictableField F.predictable v) (hv : LocalField P v)
    {g : Ω → U} (hz : Measurable (pack X Y u v g))
    {Q : Measure (PairFull U)} (he : P.map (pack X Y u v g) = Q)
    (hh : 0 < h) (hl : 0 ≤ l) (γ k x : ℝ) (n : ℕ) :
    (∫ z, bandTest γ k h l x n z ∂Q) = ∫ ω, band u v γ k h l x n ω ∂P := by
  rw [← he,integral_map hz.aemeasurable (bandTest_meas γ k h l x n).aestronglyMeasurable]
  exact integral_congr_ae (band_record pu hu pv hv X Y g hh hl γ k x n)

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.conditional_read
#print axioms SHEUnified.Group11.Fibre.DF5.conditional_read
#check @SHEUnified.Group11.Fibre.DF5.band_meas
#print axioms SHEUnified.Group11.Fibre.DF5.band_meas
#check @SHEUnified.Group11.Fibre.DF5.band_int
#print axioms SHEUnified.Group11.Fibre.DF5.band_int
#check @SHEUnified.Group11.Fibre.DF5.bandTest_meas
#print axioms SHEUnified.Group11.Fibre.DF5.bandTest_meas
#check @SHEUnified.Group11.Fibre.DF5.zoom_display
#print axioms SHEUnified.Group11.Fibre.DF5.zoom_display
#check @SHEUnified.Group11.Fibre.DF5.band_record
#print axioms SHEUnified.Group11.Fibre.DF5.band_record
#check @SHEUnified.Group11.Fibre.DF5.band_conditional
#print axioms SHEUnified.Group11.Fibre.DF5.band_conditional
#check @SHEUnified.Group11.Fibre.DF5.band_on_fibre
#print axioms SHEUnified.Group11.Fibre.DF5.band_on_fibre

import Unified.DotTakeover.Zoom18.OrdinaryImports
import Unified.DotTakeover.Survival.G19CGap
import Unified.DotTakeover.Survival.G19BSource

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19
open Unified
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {x u z : Paths.Field Ω}
    {ν δ : FM} {α j : ℝ}

theorem gap_pred_le (F : Filtration ℝ≥0 m) :
    F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ (⟨A,hA,rfl⟩ | ⟨s,A,hA,rfl⟩)
  · exact (measurableSet_singleton _).prod (F.le _ _ hA)
  exact measurableSet_Ioi.prod (F.le _ _ hA)

theorem gap_spacetime (hx : Paths.PredictableField F.predictable x) :
    Measurable (fun p : (ℝ × Ω) × ℝ => x p.1.1.toNNReal p.1.2 p.2) := by
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => x p.1.1 p.1.2 p.2) :=
    Measurable.mono hx (MeasurableSpace.prod_mono (gap_pred_le F) le_rfl) le_rfl
  exact a.comp ((measurable_fst.fst.real_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd)

def gapAmplitude (α j : ℝ) (u z : Paths.Field Ω) : Paths.Field Ω :=
  fun t w y => rootAmp α j (u t w y) (z t w y)

theorem gap_amp_pred (hu : Paths.PredictableField F.predictable u)
    (hz : Paths.PredictableField F.predictable z) (α j : ℝ) :
    Paths.PredictableField F.predictable (gapAmplitude α j u z) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have a : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have b : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => z p.1.1 p.1.2 p.2) := hz
  exact amp_meas a b α j

def rawClock (P : Measure Ω) (α : ℝ) (x : Paths.Field Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ T : ℝ≥0, (∫⁻ q, (x q.1.toNNReal w q.2 : ℝ≥0∞)^α
      ∂(volume.restrict (Ioc (0:ℝ) T)).prod volume) < ∞

theorem gap_clock_from_paths (ha : 0 < α) (hj : 1 ≤ j)
    (hx : Paths.PathData P F α (ν+δ) X x) (hu : Paths.PathData P F α ν U u)
    (e : ∀ᵐ ω ∂P, ∀ s, X s ω = U s ω + Z s ω) (top : rawClock P j x) :
    rawClock P α (gapAmplitude α j u (gapDensity x u)) := by
  have hz := gap_predictable hx.predictable hu.predictable
  refine clock_domination (x := x) (u := u) (z := gapDensity x u)
    ha hj (gap_spacetime hx.predictable)
    ((gap_spacetime hu.predictable).add (gap_spacetime hz)) ?_ top
  intro T
  filter_upwards [Measure.ae_ae_of_ae_prod (gap_left_data hx hu e).2] with w hw
  exact ae_restrict_of_ae_restrict_of_subset (fun _ hs => hs.1) hw

theorem ordered_gap_fields (ha : 0 < α) (hj : 1 ≤ j)
    (hx : Paths.PathData P F α (ν+δ) X x) (hu : Paths.PathData P F α ν U u)
    (ad : Adapted F Z) (e : ∀ᵐ ω ∂P, ∀ s, X s ω = U s ω + Z s ω)
    (top : rawClock P j x) :
    let v := gapDensity x u
    let g := gapAmplitude α j u v
    Paths.PathData P F α δ Z v ∧
    Paths.PredictableField F.predictable g ∧ rawClock P α g ∧
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), ∀ᵐ y ∂volume,
      let s := p.2.toNNReal
      x s p.1 y = u s p.1 y + v s p.1 y ∧
      (v s p.1 y : ℝ)^j ≤ (g s p.1 y : ℝ)^α ∧
      (g s p.1 y : ℝ≥0∞)^α ≤ (x s p.1 y : ℝ≥0∞)^j := by
  have hz := gap_path_data hx hu ad e
  refine ⟨hz,gap_amp_pred hu.predictable hz.predictable _ _,
    gap_clock_from_paths ha hj hx hu e top,?_⟩
  filter_upwards [(gap_left_data hx hu e).2] with p hp
  filter_upwards [hp] with y hy
  refine ⟨hy,amp_lower ha hj _ _,?_⟩
  exact (amp_upper ha hj _ _).trans_eq
    (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)^j) hy.symm)

theorem amp_zero_base {γ : ℝ} (ha : 0 < α) (hg : 0 < γ) (v : ℝ≥0) :
    rootAmp α (α*γ) 0 v = v^γ := by
  rw [rootAmp,zero_add,NNReal.zero_rpow (mul_pos ha hg).ne',tsub_zero,← NNReal.rpow_mul]
  rw [show α * γ * α⁻¹ = γ by field_simp]

theorem amp_branching (u z : ℝ≥0) : (rootAmp 2 1 u z : ℝ)^2 = z := by
  rw [← Real.rpow_two,amp_power (by norm_num : (0:ℝ)<2) le_rfl,mix_power le_rfl,
    Real.rpow_one,Real.rpow_one,NNReal.coe_add,add_sub_cancel_left,max_eq_left z.coe_nonneg]

def syncEnergy (u z : ℝ) := (Real.sqrt (u+z) - Real.sqrt u)^2

theorem sync_energy_le {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) : syncEnergy u z ≤ z := by
  have t := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hz : u ≤ u+z))
    (Real.sqrt_nonneg u)
  unfold syncEnergy
  nlinarith [Real.sq_sqrt hu,Real.sq_sqrt (add_nonneg hu hz)]

theorem sync_energy_lt {u z : ℝ} (hu : 0 < u) (hz : 0 < z) : syncEnergy u z < z := by
  have t := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hu.le (lt_add_of_pos_right u hz))
    (Real.sqrt_pos.mpr hu)
  unfold syncEnergy
  nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt (add_pos hu hz).le]

/-- If two martingale representations gave the same mean quadratic variation,
    the common-noise Gaussian pair at gamma = 1/2 could have no overlap. -/
theorem sync_disjoint {S : Type*} [MeasurableSpace S] {W : Measure S}
    {u z : S → ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (iq : Integrable (fun s => syncEnergy (u s) (z s)) W) (iz : Integrable z W)
    (same : (∫ s, syncEnergy (u s) (z s) ∂W) = ∫ s, z s ∂W) :
    ∀ᵐ s ∂W, u s = 0 ∨ z s = 0 := by
  have nn : 0 ≤ᵐ[W] (fun s => z s - syncEnergy (u s) (z s)) :=
    ae_of_all _ fun s => sub_nonneg.mpr (sync_energy_le (hu s) (hz s))
  have e := (integral_eq_zero_iff_of_nonneg_ae nn (iz.sub iq)).mp
    (by rw [integral_sub iz iq,same,sub_self])
  filter_upwards [e] with s h
  by_contra! bad
  exact (sync_energy_lt (lt_of_le_of_ne (hu s) bad.1.symm) (lt_of_le_of_ne (hz s) bad.2.symm)).ne
    (sub_eq_zero.mp h).symm

theorem incompatible_clocks {S : Type*} [MeasurableSpace S] {W : Measure S}
    {u z h : S → ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z)
    (iq : Integrable (fun s => syncEnergy (u s) (z s)) W) (iz : Integrable z W)
    (ih : Integrable (fun s => h s ^ 2) W)
    (ie : Integrable (fun s => (u s-h s)^2 + (z s-h s)^2) W)
    (small : (∫ s, (u s-h s)^2 + (z s-h s)^2 ∂W) < ∫ s, h s^2 ∂W) :
    (∫ s, syncEnergy (u s) (z s) ∂W) ≠ ∫ s, z s ∂W := by
  intro same
  refine small.not_ge (integral_mono_ae ih ie ?_)
  filter_upwards [sync_disjoint hu hz iq iz same] with s hs
  rcases hs with hs | hs <;> rw [hs] <;> nlinarith [sq_nonneg (z s - h s),sq_nonneg (u s - h s)]

end SHEUnified.Group19
end

#check @SHEUnified.Group19.gap_pred_le
#print axioms SHEUnified.Group19.gap_pred_le
#check @SHEUnified.Group19.gap_spacetime
#print axioms SHEUnified.Group19.gap_spacetime
#check @SHEUnified.Group19.gapAmplitude
#print axioms SHEUnified.Group19.gapAmplitude
#check @SHEUnified.Group19.gap_amp_pred
#print axioms SHEUnified.Group19.gap_amp_pred
#check @SHEUnified.Group19.rawClock
#print axioms SHEUnified.Group19.rawClock
#check @SHEUnified.Group19.gap_clock_from_paths
#print axioms SHEUnified.Group19.gap_clock_from_paths
#check @SHEUnified.Group19.ordered_gap_fields
#print axioms SHEUnified.Group19.ordered_gap_fields
#check @SHEUnified.Group19.amp_zero_base
#print axioms SHEUnified.Group19.amp_zero_base
#check @SHEUnified.Group19.amp_branching
#print axioms SHEUnified.Group19.amp_branching
#check @SHEUnified.Group19.syncEnergy
#print axioms SHEUnified.Group19.syncEnergy
#check @SHEUnified.Group19.sync_energy_le
#print axioms SHEUnified.Group19.sync_energy_le
#check @SHEUnified.Group19.sync_energy_lt
#print axioms SHEUnified.Group19.sync_energy_lt
#check @SHEUnified.Group19.sync_disjoint
#print axioms SHEUnified.Group19.sync_disjoint
#check @SHEUnified.Group19.incompatible_clocks
#print axioms SHEUnified.Group19.incompatible_clocks

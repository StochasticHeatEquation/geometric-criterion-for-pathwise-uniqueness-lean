import Unified.DotTakeover.Survival.G19BAnalytic

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group19

theorem equal_density_le {x u : ℝ → ℝ≥0} (mx : Measurable x) (mu : Measurable u)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (ex : ρ = volume.withDensity (fun y => (x y : ℝ≥0∞)))
    (eu : ρ = volume.withDensity (fun y => (u y : ℝ≥0∞))) : x ≤ᵐ[volume] u := by
  let A := {y | u y ≤ x y}
  have ma : MeasurableSet A := measurableSet_le mu mx
  obtain ⟨ix,hx⟩ := density_charge mx ex ma
  obtain ⟨iu,hu⟩ := density_charge mu eu ma
  have h : 0 ≤ᵐ[volume.restrict A] fun y => (x y:ℝ) - (u y:ℝ) :=
    (ae_restrict_mem ma).mono fun y hy => sub_nonneg.mpr (NNReal.coe_le_coe.mpr hy)
  have e := (integral_eq_zero_iff_of_nonneg_ae h (ix.sub iu)).mp
    (by rw [integral_sub ix iu,← hx,← hu,sub_self])
  filter_upwards [(ae_restrict_iff' ma).mp e] with y hy
  rcases le_total (u y) (x y) with p | p
  · exact (NNReal.eq (sub_eq_zero.mp (hy p))).le
  exact p

theorem density_sum {x u v : ℝ → ℝ≥0}
    (mx : Measurable x) (mu : Measurable u) (mv : Measurable v)
    {ρ ν δ : Measure ℝ} [IsFiniteMeasure ρ] (split : ρ = ν + δ)
    (ex : ρ = volume.withDensity (fun y => (x y : ℝ≥0∞)))
    (eu : ν = volume.withDensity (fun y => (u y : ℝ≥0∞)))
    (ev : δ = volume.withDensity (fun y => (v y : ℝ≥0∞))) :
    ∀ᵐ y ∂volume, x y = u y + v y := by
  have e : ρ = volume.withDensity (fun y => ((u y+v y:ℝ≥0) : ℝ≥0∞)) := by
    simp only [ENNReal.coe_add]
    rw [split,eu,ev]
    exact (withDensity_add_left mu.coe_nnreal_ennreal _).symm
  filter_upwards [equal_density_le mx (mu.add mv) ex e,
    equal_density_le (mu.add mv) mx e ex] with y h k using le_antisymm h k

theorem reorder_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {T : Measure ℝ} [SFinite T] {q : (ℝ × Ω) × ℝ → Prop}
    (mq : MeasurableSet {z | q z})
    (hq : ∀ᵐ w ∂P, ∀ᵐ s ∂T, ∀ᵐ y ∂volume, q ((s,w),y)) :
    ∀ᵐ z ∂(T.prod P).prod volume, q z := by
  apply (Measure.ae_prod_iff_ae_ae mq).mpr
  have m : MeasurableSet {p : ℝ × Ω | ∀ᵐ y ∂volume, q (p,y)} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) mq.compl) measurable_const
  exact (Measure.ae_prod_iff_ae_ae m).mpr ((Measure.ae_ae_comm
    (p := fun s w => ∀ᵐ y ∂volume, q ((s,w),y)) m).mpr hq)

def rootAmp (α j : ℝ) (u v : ℝ≥0) : ℝ≥0 := ((u+v)^j-u^j)^(α⁻¹)

theorem amp_meas {B : Type*} [MeasurableSpace B] {u v : B → ℝ≥0}
    (mu : Measurable u) (mv : Measurable v) (α j : ℝ) :
    Measurable (fun p => rootAmp α j (u p) (v p)) :=
  (((mu.add mv).pow_const j).sub (mu.pow_const j)).pow_const _

theorem amp_power {α j : ℝ} (ha : 0 < α) (hj : 1 ≤ j) (u v : ℝ≥0) :
    (rootAmp α j u v : ℝ)^α = (mix j (u+v) u : ℝ)^j := by
  unfold rootAmp mix
  simp only [NNReal.coe_rpow,Real.rpow_inv_rpow (NNReal.coe_nonneg _) ha.ne',
    Real.rpow_inv_rpow (NNReal.coe_nonneg _) (zero_lt_one.trans_le hj).ne']

theorem amp_lower {α j : ℝ} (ha : 0 < α) (hj : 1 ≤ j) (u v : ℝ≥0) :
    (v:ℝ)^j ≤ (rootAmp α j u v : ℝ)^α := by
  rw [amp_power ha hj,mix_power hj,NNReal.coe_add]
  exact (gap_power_bound u.coe_nonneg v.coe_nonneg hj).trans (le_max_left ..)

theorem amp_upper {α j : ℝ} (ha : 0 < α) (hj : 1 ≤ j) (u v : ℝ≥0) :
    (rootAmp α j u v : ℝ≥0∞)^α ≤ ((u+v:ℝ≥0) : ℝ≥0∞)^j := by
  rw [← ENNReal.coe_rpow_of_nonneg _ ha.le,← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hj),
    ENNReal.coe_le_coe,← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_rpow,amp_power ha hj]
  exact Real.rpow_le_rpow (NNReal.coe_nonneg _) (mix_le hj _ _) (zero_le_one.trans hj)

end SHEUnified.Group19
end

#check @SHEUnified.Group19.equal_density_le
#print axioms SHEUnified.Group19.equal_density_le
#check @SHEUnified.Group19.density_sum
#print axioms SHEUnified.Group19.density_sum
#check @SHEUnified.Group19.reorder_ae
#print axioms SHEUnified.Group19.reorder_ae
#check @SHEUnified.Group19.rootAmp
#print axioms SHEUnified.Group19.rootAmp
#check @SHEUnified.Group19.amp_meas
#print axioms SHEUnified.Group19.amp_meas
#check @SHEUnified.Group19.amp_power
#print axioms SHEUnified.Group19.amp_power
#check @SHEUnified.Group19.amp_lower
#print axioms SHEUnified.Group19.amp_lower
#check @SHEUnified.Group19.amp_upper
#print axioms SHEUnified.Group19.amp_upper

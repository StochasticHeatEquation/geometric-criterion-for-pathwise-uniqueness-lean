import Unified.L15Boundary.PairOriginal

/-! Keep the physical integrand and its square clock exactly fixed.
For the white driving measure √2 W, divide the killed mass and its
backward pairing by √2 instead. Weights, terminal indicators, noise,
localizing levels and the dominating true martingale are unchanged. -/
open MeasureTheory Filter Set Group06.Disjoint SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Physical
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h α β : ℝ}

def unitFactor : ℝ := (Real.sqrt 2)⁻¹

theorem unit_pos : 0 < unitFactor := by unfold unitFactor; positivity
theorem unit_le : unitFactor ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))

theorem local_scale {s T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (loc : LocalOn P F s T X) :
    LocalOn P F s T (fun t x => unitFactor * X t x) := by
  obtain ⟨r,mono,stop,start,finish,mart⟩ := loc
  exact ⟨r,mono,stop,start,finish,fun n => (mart n).smul unitFactor⟩

def inWalshUnits (e : FarPair.Label P F q H a K C c h) :
    FarPair.Label P F q H a K C (unitFactor*c) h where
  t := e.t
  x := e.x
  tx := e.tx
  J := e.J
  rad := e.rad
  w := e.w
  wm := e.wm
  wb := e.wb
  I := e.I
  im := e.im
  ib := e.ib
  M := e.M
  mart := e.mart
  mn := e.mn
  start := e.start
  mass := fun t x => unitFactor * e.mass t x
  dom := by
    intro t ht
    filter_upwards [e.dom t ht,e.mn t ht] with x le nn
    exact (mul_le_mul_of_nonneg_left le unit_pos.le).trans
      (mul_le_of_le_one_left nn unit_le)
  success := by
    intro t ht
    filter_upwards [e.success t ht] with x hx
    intro hi
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx hi) unit_pos.le
  X := fun v t x => unitFactor * e.X v t x
  xm := fun v hv t ht => (e.xm v hv t ht).const_mul unitFactor
  xn := fun v hv => (e.xn v hv).mono fun _ h t ht => mul_nonneg unit_pos.le (h t ht)
  loc := fun v hv => local_scale (e.loc v hv)
  endpoint := fun v hv => (e.endpoint v hv).mono fun _ h => congrArg (unitFactor * ·) h
  bound := fun v hv t ht => (e.bound v hv t ht).mono fun _ h =>
    mul_le_mul_of_nonneg_left h unit_pos.le

theorem supplied_in_units {e : FarPair.Label P F q H a K C c h}
    (sup : FarPair.Supplied.{w,u} e) : FarPair.Supplied.{w,u} (inWalshUnits e) := by
  obtain ⟨Ξ,mΞ,Q,pr,B,ν,actual⟩ := sup
  let d : ℝ≥0 := ⟨unitFactor,unit_pos.le⟩
  refine ⟨Ξ,mΞ,Q,pr,B,fun t x => d • ν t x,actual.schedule,?_,?_,?_,actual.successProb⟩
  · intro t ht
    filter_upwards [actual.support t ht] with x hx
    change ((d • ν t x : FiniteMeasure ℝ) : Measure ℝ) (e.J t)ᶜ = 0
    rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply,hx,smul_zero]
  · intro t ht
    filter_upwards [actual.actualMass t ht] with x hx
    change unitFactor * e.mass t x = ((d • ν t x : FiniteMeasure ℝ) : Measure ℝ).real univ
    rw [FiniteMeasure.toMeasure_smul,measureReal_nnreal_smul_apply,hx]
    rfl
  · intro v hv t ht
    filter_upwards [actual.actualPair v hv t ht] with x hx
    change unitFactor * e.X v t x = ∫ y, FarPair.survival Q B e.J t v y
      ∂((d • ν t x : FiniteMeasure ℝ) : Measure ℝ)
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,hx]
    rfl

end SHEUnified.PairFive.Physical

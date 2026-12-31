import L14Increment.Subsequence
import L14Increment.HeatEvent
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Local17.Physical L14Amplitude Group12.Increment

def slab (t : ℝ≥0) : Measure (ℝ≥0 × ℝ) :=
  (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)).prod volume

def slice (x : Paths.Field Ω) (ω : Ω) (z : ℝ≥0 × ℝ) := x z.1 ω z.2

omit m in
theorem gap_power {j : ℝ} (hj : 0 < j) (x u : Paths.Field Ω) (ω : Ω) (d : ℝ≥0)
    (y : ℝ) (l : u d ω y ≤ x d ω y) :
    (excessField j u (gap x u) d ω y : ℝ)^j =
      (x d ω y:ℝ)^j - (u d ω y:ℝ)^j := by
  rw [← NNReal.coe_rpow,field_pow hj,Group12.Increment.gap,add_tsub_cancel_of_le l,
    NNReal.coe_sub (NNReal.rpow_le_rpow l hj.le),NNReal.coe_rpow,NNReal.coe_rpow]

theorem gap_charge (x u : Paths.Field Ω) (ω : Ω) {j : ℝ} (hj : 0 < j)
    (α : ℝ) (f : Resolve.Probe) (r : ℝ) (t : ℝ≥0)
    (l : ∀ᵐ z ∂slab t, slice u ω z ≤ slice x ω z)
    (h : Integrable (fun z => (back f r t z)^α *
      ((slice x ω z:ℝ)^j - (slice u ω z:ℝ)^j)) (slab t)) :
    Resolve.charge (excessField j u (gap x u)) α j f r t ω =
      ∫ z, (back f r t z)^α * ((slice x ω z:ℝ)^j - (slice u ω z:ℝ)^j) ∂slab t := by
  unfold slab at *
  rw [Resolve.charge_eq,integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,Measure.ae_ae_of_ae_prod l] with s hs h'
  apply integral_congr_ae
  filter_upwards [h'] with y hy
  rw [gap_power hj x u ω s y hy]
  simp only [back,onTime,indicator_of_mem hs,slice]

omit m in
theorem row_charge (i : Option Stable.Index) (γ : ℝ) (n : ℕ) (x u : Paths.Field Ω)
    (g : Test) (t : ℝ≥0) (ω : Ω) (h : Integrable
      (fun z => clock i γ n (g z) z.2 (slice x ω z) (slice u ω z)) (slab t)) :
    (row i n).charge γ x u g t ω =
      ∫ z, clock i γ n (g z) z.2 (slice x ω z) (slice u ω z) ∂slab t :=
  (integral_prod _ h).symm

variable {E : Type*} [MeasurableSpace E] {m0 : Measure E}
    {φ : ℕ → ℕ} {v w : ℕ → E → ℝ≥0} {X U : E → ℝ≥0}

theorem power_integrable (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hw : Energy m0 w X) {c : E → ℝ} {C : ℝ} (mc : Measurable c) (hc : ∀ z, c z ∈ Icc 0 C) :
    Integrable (fun z => (c z)^orderedAlpha i * (X z:ℝ)^(orderedAlpha i*γ)) m0 := by
  have h := alpha_range i
  have m : Measurable (fun z => (c z)^orderedAlpha i * (X z:ℝ)^(orderedAlpha i*γ)) := by
    have := hw.2.1
    fun_prop
  refine (hw.2.2.2.1.const_mul (C^orderedAlpha i)).mono_nonneg m.aestronglyMeasurable ?_ ?_
  · exact ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (hc z).1 _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  exact ae_of_all _ fun z => mul_le_mul (Real.rpow_le_rpow (hc z).1 (hc z).2
    (zero_lt_one.trans h.1).le) (power_major h hg _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (Real.rpow_nonneg ((hc z).1.trans (hc z).2) _)

theorem clock_integrable (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (n : ℕ) {c y : E → ℝ} {C : ℝ} (mw : Measurable X) (mv : Measurable U)
    (hX : Integrable (fun z => mass (X z)) m0) (l : ∀ᵐ z ∂m0, U z ≤ X z)
    (mc : Measurable c) (hc : ∀ z, c z ∈ Icc 0 C) (my : Measurable y) :
    Integrable (fun z => clock i γ n (c z) (y z) (X z) (U z)) m0 :=
  (hX.const_mul (C^orderedAlpha i)).mono_nonneg
    (clock_meas i γ n mc my mw mv).aestronglyMeasurable
    (l.mono fun z h => (clock_bound i hg n (hc z) (y z) h).1)
    (l.mono fun z h => (clock_bound i hg n (hc z) (y z) h).2)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.gap_power
#print axioms SHEUnified.L14Increment.gap_charge
#print axioms SHEUnified.L14Increment.row_charge
#print axioms SHEUnified.L14Increment.power_integrable
#print axioms SHEUnified.L14Increment.clock_integrable

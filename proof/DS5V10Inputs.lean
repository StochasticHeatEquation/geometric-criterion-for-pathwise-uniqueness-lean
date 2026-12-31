import DS5V10Case
import DS5PhysicalGrowth

/-! Conversions between the statements at scale 2^(-J). Finite fourth
    moment and integrability of the actual Gaussian heat integrand
    are used before passing to nonnegative extended-real integrals. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Unified.Local16 Unified.Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.DC30
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 3000000
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.Local16.Strong (State Fixed)
open Unified.Theory07.Killing (s s_pos)
open DS5.Success (admissibleStart)
open DS5.Ordered (PhysicalGrowth PhysicalTube WhiteEstimate MarkEstimate gapMass Ordered)
open G23.JointLaw (Space)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {j : Stable.Index} {H R d c' : ℝ}
  {x y : State} {π : Measure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

theorem mesh_value (J : ℕ) : (meshScale J : ℝ) = s J := by
  simp [meshScale,s,div_pow]

theorem mesh_bound {J₀ : ℕ} (hj : s J ≤ s J₀) : J₀ ≤ J := by
  by_contra! bad
  have anti : StrictAnti s :=
    pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  exact (anti bad).not_ge hj

theorem heat_bound (y : State) {r B : ℝ} (hr : 0 < r)
    (hi : (∫ z, heatKernel r (0-z) ∂y.toMeasure) ≤ B) :
    baseHeat y r ≤ ENNReal.ofReal B := by
  have ii : Integrable (fun z : ℝ => heatKernel r (-z)) y.toMeasure := by
    refine Integrable.mono' (integrable_const (heatKernel r 0))
      ((continuous_heatKernel hr).comp continuous_neg).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero hr _
  unfold baseHeat
  rw [← ofReal_integral_eq_lintegral_ofReal ii
    (ae_of_all _ fun _ => heatKernel_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [zero_sub] using hi)

def asCase (Z : ClockRoot.Driver P F α) (b : Fixed α)
    (hx : SchemePath Z b.scheme γ x X u) (hy : SchemePath Z b.scheme γ y Y v)
    (ho : Ordered P X Y) (hcc : c' ≤ c)
    (init : admissibleStart c C k J x y d π) :
    SchemeCase P F α γ k c' C J where
  ξ := b.ξ
  A := b.A
  d := d
  π := π
  πprob := init.2.1
  μ := x
  ν := y
  X := X
  Y := Y
  u := u
  v := v
  hξ := b.pos
  interval := b.interval
  pos := init.1
  between := by
    rw [mesh_value]
    exact ⟨(mul_le_mul_of_nonneg_right hcc
      (Real.rpow_nonneg (s_pos J).le _)).trans init.2.2.2.1,init.2.2.2.2.1⟩
  starts := init.2.2.1
  fourth := by
    rw [mesh_value,← ofReal_integral_eq_lintegral_ofReal init.2.2.2.2.2.1
      (ae_of_all _ fun z => show (0:ℝ) ≤ z^4 by positivity)]
    exact ENNReal.ofReal_le_ofReal init.2.2.2.2.2.2.1
  heat := by
    rw [mesh_value]
    intro t ht
    have pos := (s_pos J).trans_le ht.1
    exact heat_bound y (by positivity) (init.2.2.2.2.2.2.2 t ht)
  driven := ⟨Z,b.bounded,b.full,hx,hy⟩
  ordered := by
    filter_upwards [ho] with w hw t _
    exact hw t

theorem at_mass (h : 1-(1/4:ℝ) ≤ (Bias.law P (ratio X Y d) 2).real
    {w | ∀ t ∈ Set.Icc 0 (1-(meshScale J:ℝ)),
      R⁻¹ * ((meshScale J:ℝ)+t)^H ≤ massDifference X Y w t.toNNReal ∧
      massDifference X Y w t.toNNReal ≤ R}) :
    PhysicalTube P X Y d J H R := by
  rw [mesh_value] at h
  have nonneg : 0 ≤ 1-s J := sub_nonneg.mpr (by
    exact pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have sets : {w | ∀ t ∈ Set.Icc 0 (1-s J),
      R⁻¹ * (s J+t)^H ≤ massDifference X Y w t.toNNReal ∧
      massDifference X Y w t.toNNReal ≤ R} =
      {w | ∀ t : ℝ≥0, t ≤ DS5.Success.last J →
        R⁻¹ * (s J + (t:ℝ))^H ≤ gapMass X Y t w ∧ gapMass X Y t w ≤ R} := by
    ext w
    constructor
    · intro hw t ht
      have le : (t:ℝ) ≤ (DS5.Success.last J:ℝ) := NNReal.coe_le_coe.mpr ht
      rw [DS5.Success.last,Real.coe_toNNReal _ nonneg] at le
      have val := hw (t:ℝ) ⟨t.coe_nonneg,le⟩
      simp only [Real.toNNReal_coe] at val
      exact val
    · intro hw t ht
      have le : t.toNNReal ≤ DS5.Success.last J := Real.toNNReal_mono ht.2
      have val := hw _ le
      rw [Real.coe_toNNReal _ ht.1] at val
      exact val
  rw [sets,show 1-(1/4:ℝ) = 3/4 by norm_num] at h
  exact h

#print axioms mesh_value
#print axioms mesh_bound
#print axioms heat_bound
#print axioms at_mass
end DS5.V10

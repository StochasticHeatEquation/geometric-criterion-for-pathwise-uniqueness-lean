import CMHeatMoment

/-! Exact geometric constants in the physical terminal heat estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

variable {b : ℝ} {N : ℕ} {X : Paths.Process Ω} [F.IsComplete P] [F.IsRightContinuous]

def gridSchemes (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (X : Paths.Process Ω)
    (α γ k x b : ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, scaledScheme P F X α γ k x (b^(N-i)).toNNReal

theorem price_eq (hb : 0 < b) (i : ℕ) (α γ q : ℝ) :
    ((constant α γ q) * ((b^i).toNNReal:ℝ≥0∞)^((1-α*γ/2)/α)).toReal ^ q =
      shortPrice α γ q * shortRatio α γ q b ^ i := by
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.coe_toReal,
    Real.coe_toNNReal _ (by positivity),Real.mul_rpow ENNReal.toReal_nonneg
      (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (pow_nonneg hb.le i)]
  unfold shortPrice shortRatio
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul hb.le,
    ← Real.rpow_natCast,← Real.rpow_mul hb.le,mul_comm]

set_option maxHeartbeats 1800000 in
theorem heat_grid (mx : ∀ t, Measurable (X t)) (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hqa : q < α) (hb : 0 < b) (hb' : b ≤ 1)
    (s : ℝ≥0) {h : ℝ≥0} (eq : (h:ℝ)=b^N) (H : gridSchemes P F X α γ k x b N) :
    ∀ i ≤ N,
      let g := fun ω => lossAt x k b q N i (X s ω) (X (s+h) ω)
      Integrable g P ∧ ∀ᵐ ω ∂P,
        P[g | F s] ω ≤ shortPrice α γ q * shortRatio α γ q b ^ i := by
  intro i hi
  let l := (b^(N-i)).toNNReal
  let δ := (b^i).toNNReal
  have el : (l:ℝ) = b^(N-i) := Real.coe_toNNReal _ (by positivity)
  have ed : (δ:ℝ) = b^i := Real.coe_toNNReal _ (by positivity)
  have hd : 0 < δ := NNReal.coe_pos.mp (by rw [ed]; positivity)
  have hu : δ ≤ 1 := by
    rw [←NNReal.coe_le_coe,NNReal.coe_one,ed]
    exact pow_le_one₀ hb.le hb'
  have ec : (l:ℝ)*δ = b^N := by rw [el,ed,←pow_add,Nat.sub_add_cancel hi]
  have et : l*δ = h := by apply NNReal.eq; rw [NNReal.coe_mul,ec,eq]
  have ht := one_heat mx ha hj hqa s l δ hd hu (H i hi)
  rw [ec,et,el,price_eq hb i] at ht
  exact ht

end DotCM.Mix
#check @DotCM.Mix.price_eq
#print axioms DotCM.Mix.price_eq
#check @DotCM.Mix.heat_grid
#print axioms DotCM.Mix.heat_grid

import ClockPower

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Theory13.DC30 (LocalExp RatePast)
variable {a : State I} {w : I → ℝ} {p : Unified.Theory11.Path I} {v : ℝ}

variable {W₀ : ℤ → ℝ}

theorem outside_twice (a : State I) (j : ℤ) :
    Theory13.ext0 I (zeroOutside I a) j = Theory11.ext0 a j := by
  by_cases h : j ∈ I <;> simp [Theory13.ext0,Theory11.ext0,zeroOutside,h]

theorem heat_site (M : Model I) (a : State I) (i : I) :
    Theory13.heat I M.l (zeroOutside I a) i.val = heat M a i := by
  simp only [Theory13.heat,outside_twice,heat,zeroOutside,dite_eq_left i.property]

theorem cell_laplace (M : Model I) (a : State I) (W₀ : ℤ → ℝ) :
    Theory13.laplace I M.l (zeroOutside I a) W₀ =
      Real.exp (-cellForm (meshWeight M fun i => W₀ i.val) a) := by
  rw [Theory13.laplace,← Finset.sum_attach,Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zeroOutside,dite_eq_left i.property,meshWeight]
  ring

theorem cell_rate (M : Model I) (α : Stable.Index)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hb : M.b = sigma0 ξ γ)
    (ha : 0 ≤ a) (hw : ∀ i ∈ I, 0 ≤ W₀ i) :
    Theory13.DC30.logRate I M.l α.val (zeroOutside I M.e) (Theory13.exponent ξ γ α.val)
      (zeroOutside I a) W₀ =
      pathRate M α (fun i => W₀ i.val) a := by
  have he (i : ℤ) (hi : i ∈ I) : zeroOutside I M.e i = 0 ∨ zeroOutside I M.e i = 1 := by
    simpa only [zeroOutside,dite_eq_left hi] using M.binary ⟨i,hi⟩
  have h0 (i : ℤ) (hi : i ∈ I) : 0 ≤ zeroOutside I a i := by
    simpa only [zeroOutside,dite_eq_left hi] using (show 0 ≤ a ⟨i,hi⟩ from ha ⟨i,hi⟩)
  rw [Theory13.DC30.forward_rate (zero_lt_one.trans α.property.1) hξ hg he h0 hw,
    pathRate,sub_eq_neg_add]
  congr 1
  · rw [← Finset.sum_attach,Finset.mul_sum]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heat_site M,meshWeight,mul_assoc]
  · rw [← Finset.sum_attach,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zeroOutside,dite_eq_left i.property,hb]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.outside_twice
#print axioms Unified.Theory12.DC30.outside_twice
#check Unified.Theory12.DC30.heat_site
#print axioms Unified.Theory12.DC30.heat_site
#check Unified.Theory12.DC30.cell_laplace
#print axioms Unified.Theory12.DC30.cell_laplace
#check Unified.Theory12.DC30.cell_rate
#print axioms Unified.Theory12.DC30.cell_rate

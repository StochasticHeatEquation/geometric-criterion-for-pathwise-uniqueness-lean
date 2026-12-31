import Unified.Theory02.Lift

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Unified.Theory02

def first : SmoothPair where
  u := test 0
  v := fun x => -test 1 x
  U := basis 0
  V := -basis 1
  hu := (test_mem 0).coeFn_toLp
  hv := (Lp.coeFn_neg (basis 1)).trans ((test_mem 1).coeFn_toLp.neg)
  diff := diff_g

def second : SmoothPair where
  u := test 2
  v := fun x => 2 * test 1 x - test 3 x
  U := basis 2
  V := (2:ℝ) • basis 1 - basis 3
  hu := (test_mem 2).coeFn_toLp
  hv := by
    have hb (j : ℕ) : ⇑(basis j) =ᵐ[volume] test j := (test_mem j).coeFn_toLp
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • basis 1) (basis 3),
      Lp.coeFn_smul (2:ℝ) (basis 1), hb 1, hb 3] with x hx hs h1 h3
    rw [hx, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h3]
  diff := diff_t

variable {l : ℝ} {μ : Measure ℝ}

theorem actualEntries (hl : 0 < l) :
    Entries (kernel l) (first.vec l) (second.vec l) :=
  kernelEntries gaussianMass gaussianDerivative
    (vec_inner hl first first) (vec_inner hl first second) (vec_inner hl second second)

theorem actualKernel [IsFiniteMeasure μ] (hl : 0 < l) (a b : ℝ) :
    2*(a*(∫ x, test 0 x ∂μ) + b*(∫ x, test 2 x ∂μ)) -
      (kernel l).q a b - energy l μ ≤ 0 :=
  kernel_projection (feature_inner hl) (fun x => reproduce hl x first)
    (fun x => reproduce hl x second) (actualEntries hl) a b

/-- Both support tests for one density, with no abstract Hilbert-space input. -/
theorem actualRows [IsFiniteMeasure μ] (hl : 0 < l)
    {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    {Y : Row} (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy l μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ)
    (a b : ℝ) :
    evalRow (gramRow 5 mass a b) Y ≤ 0 ∧
    evalRow (gramRow 6 (kernel l) a b) Y ≤ 0 := by
  have density (j : ℕ) : (∫ x, test j x ∂μ) = ∫ x, test j x * n x := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul₀
      hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  rw [evalGram _ _ _ _ _ h0, evalGram _ _ _ _ _ h0, hD, hC, hG, hT]
  refine ⟨?_, actualKernel hl a b⟩
  rw [density 0, density 2]
  exact density_projection hn a b

theorem actualSupport [IsFiniteMeasure μ] (hl : 0 < l)
    {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    {Y : Row} (hy : ∀ i, 0 ≤ Y i) (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy l μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ)
    (a b : ℝ) {r : Packed} (hs : r.scaled)
    (hen : (∀ i, r.lower i ≤ gramRow 5 mass a b i) ∨
           (∀ i, r.lower i ≤ gramRow 6 (kernel l) a b i)) :
    evalRow r.coeff Y ≤ 0 := by
  have h := actualRows hl hn hn0 hμ h0 hD hC hG hT a b
  exact hen.elim (fun e => packed_bound hs e hy h.1) (fun e => packed_bound hs e hy h.2)

#check actualRows
#check actualSupport
#print axioms actualEntries
#print axioms actualKernel
#print axioms actualRows
#print axioms actualSupport
end Unified.Theory02

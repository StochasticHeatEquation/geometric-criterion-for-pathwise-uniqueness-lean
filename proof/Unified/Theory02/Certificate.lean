import Unified.Theory02.Kernel

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Unified.Theory02

/-- Offset-binary layout of Arithmetic.Scale at 97384126. -/
def signed (bits data col : ℕ) : ℤ :=
  Int.ofNat ((data >>> (bits * col)) % (2^bits)) - Int.ofNat (2^(bits-1))

structure Packed where
  exponent : ℕ
  coefficients : ℕ
  lowers : ℕ

def Packed.scaled (r : Packed) : Prop :=
  (0 : ℤ) < 2^r.exponent ∧ ∀ i : ℕ, i < 19 →
    let a := signed 96 r.coefficients i
    let L := signed 320 r.lowers i
    a * 2^224 ≤ L * 2^r.exponent ∧ L * 2^r.exponent < (a+1) * 2^224

def Packed.coeff (r : Packed) : Row := fun i => (signed 96 r.coefficients i.val : ℝ)
def Packed.lower (r : Packed) : Row := fun i => (signed 320 r.lowers i.val : ℝ)/2^224

theorem packed_bound {r : Packed} {Y c : Row} (hs : r.scaled)
    (hen : ∀ i, r.lower i ≤ c i) (hy : ∀ i, 0 ≤ Y i) (hc : evalRow c Y ≤ 0) :
    evalRow r.coeff Y ≤ 0 :=
  integerRow hy hc (fun i => signed 96 r.coefficients i.val)
    (fun i => signed 320 r.lowers i.val) r.exponent
    (fun i => (hs.2 i.val i.isLt).1) hen

/-- The same functions realise the Gaussian tests and their weak derivatives. -/
structure SobolevTests (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : ℝ) (K : ℝ → E) where
  p : E
  q : E
  value : E → Lsq
  slope : E → Lsq
  formula : ∀ x y, ⟪x,y⟫_ℝ =
    (⟪slope x,slope y⟫_ℝ + l^2*⟪value x,value y⟫_ℝ)/(2*l)
  vg : value p = basis 0
  vt : value q = basis 2
  dg : slope p = -basis 1
  dt : slope q = (2:ℝ) • basis 1 - basis 3
  rg : ∀ x, ⟪p,K x⟫_ℝ = test 0 x
  rt : ∀ x, ⟪q,K x⟫_ℝ = test 2 x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℝ} {K : ℝ → E}

theorem SobolevTests.entries (s : SobolevTests E l K) : Entries (kernel l) s.p s.q := by
  apply kernelEntries gaussianMass gaussianDerivative
  · simpa only [s.vg, s.dg] using s.formula s.p s.p
  · simpa only [s.vg, s.vt, s.dg, s.dt] using s.formula s.p s.q
  · simpa only [s.vt, s.dt] using s.formula s.q s.q

/-- Original integer support row, with the catalogue choice kept explicit. -/
theorem gram_support [CompleteSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    (rep : ∀ x y, ⟪K x,K y⟫_ℝ = exp (-l * |x-y|)) (s : SobolevTests E l K)
    {Y : Row} (hy : ∀ i, 0 ≤ Y i) (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy l μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ)
    (a b : ℝ) {r : Packed} (hs : r.scaled)
    (hen : (∀ i, r.lower i ≤ gramRow 5 mass a b i) ∨
           (∀ i, r.lower i ≤ gramRow 6 (kernel l) a b i)) :
    evalRow r.coeff Y ≤ 0 := by
  have density (j : ℕ) : (∫ x, test j x ∂μ) = ∫ x, test j x * n x := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul₀
      hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  rcases hen with h | h
  · apply packed_bound hs h hy
    rw [evalGram _ _ _ _ _ h0, hD, hG, hT, density 0, density 2]
    exact density_projection hn a b
  · apply packed_bound hs h hy
    rw [evalGram _ _ _ _ _ h0, hC, hG, hT]
    exact kernel_projection rep s.rg s.rt s.entries a b

#print axioms packed_bound
#print axioms SobolevTests.entries
#print axioms gram_support
end Unified.Theory02

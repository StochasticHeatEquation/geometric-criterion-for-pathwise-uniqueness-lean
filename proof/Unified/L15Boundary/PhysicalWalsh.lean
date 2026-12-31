import Unified.L15Boundary.WalshUnits

/-! The Walsh integral is in canonical W units, while the stochastic
term in the original equation is √2 times that integral. Every n and
every earlier time in the stopped interval use the very same clock. -/
open MeasureTheory Filter Set Group06.Disjoint SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Physical
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h α β : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous]
variable {e : FarPair.Label P F q H a K C c h} {W : WhiteNoise P F}

def WhitePair (e : FarPair.Label P F q H a K C c h) (W : WhiteNoise P F) : Prop :=
  ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g),
    (∀ t z y, t ∉ Ioc e.t v → g t z y = 0) ∧ (∀ᵐ z ∂P, pathEnergy g v z < ∞) ∧
    (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
      z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
    ∀ n : ℕ, 0 < n → ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ᵐ z ∂P, Continuous (fun t => J t z)) ∧
      (∀ t, J t =ᵐ[P] (integralUpTo W (hg.stopField (FarPair.hitTime hg v n))
        (FarPair.hit_mem (P:=P) hg v n) t : Ω → ℝ)) ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, r ≤ FarPair.cut (pathEnergy g) v n z →
        e.X v r z = e.X v e.t z + Real.sqrt 2 * (J r z - J e.t z)

theorem WhitePair.toWalsh (data : WhitePair e W) :
    FarPair.OnWalsh (inWalshUnits e) W := by
  intro v hv
  obtain ⟨g,hg,sup,finite,space,stopped⟩ := data v hv
  refine ⟨g,hg,sup,finite,space,?_⟩
  intro n hn
  obtain ⟨J,con,represent,eq⟩ := stopped n hn
  refine ⟨J,con,represent,?_⟩
  filter_upwards [eq] with z hz
  intro r hr le
  change unitFactor * e.X v r z = unitFactor * e.X v e.t z + (J r z - J e.t z)
  rw [hz r hr le,mul_add,← mul_assoc,unitFactor,inv_mul_cancel₀ (by positivity),one_mul]

theorem WhitePair.unstopped (data : WhitePair e W) :
    ∀ v ∈ Icc e.t 2, ∃ (g : ℝ≥0 → Ω → ℝ → ℝ) (hg : PredictableField F g)
      (hi : LocallySquareIntegrable P g),
      (∀ᵐ z ∂(volume : Measure ℝ).prod (P.prod (volume : Measure ℝ)),
        z.1.toNNReal ∈ Ioc e.t v → z.2.2 ∉ e.J z.1.toNNReal → zeroExtendField g z = 0) ∧
      ∀ᵐ z ∂P, ∀ r ∈ Icc e.t v, e.X v r z = e.X v e.t z + Real.sqrt 2 *
        (localIntegral W hg hi r z - localIntegral W hg hi e.t z) := by
  intro v hv
  obtain ⟨g,hg,hi,sup,all⟩ := FarPair.walshFinite _ data.toWalsh v hv
  refine ⟨g,hg,hi,sup,?_⟩
  filter_upwards [all] with z hz
  intro r hr
  let d := localIntegral W hg hi r z - localIntegral W hg hi e.t z
  have eq : unitFactor * e.X v r z = unitFactor * e.X v e.t z + d := hz r hr
  apply mul_left_cancel₀ unit_pos.ne'
  rw [mul_add,← mul_assoc,show unitFactor * Real.sqrt 2 = 1 from inv_mul_cancel₀ (by positivity),
    one_mul]
  exact eq

def Common {ι : Type v} (d : ι → FarPair.Label P F q H a K C c h) (α : ℝ) : Prop :=
  (α = 2 ∧ ∃ W : WhiteNoise P F, ∀ i, WhitePair (d i) W) ∨
    ∃ (δ : Unified.Stable.Index) (_ : δ.val = α) (N : Unified.Stable.MarkedPRM δ P F),
      ∀ i, FarPair.OnStable (d i) N

end SHEUnified.PairFive.Physical

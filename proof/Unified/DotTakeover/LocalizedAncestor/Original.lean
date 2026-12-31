import Unified.DotTakeover.LocalizedAncestor.Transfer
import Unified.DotTakeover.LocalizedAncestor.Usable
import DF5Return
import Unified.Local17.WeakRealization

/-! V8 localized-ancestor-sum-proof.
Statement 42bcca5edb78a935d1e6e5152bd459c61d03ad890c0949db048ac7221285aafe.
Proof 1a165561e4e1cae5c52faf38c550054cd4c2061fd04effa912176aba83cc4cde.
This is a conditional theorem. The original ancestors-proof remains an input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16
open Unified.Local17.Physical (powerIndex whiteExistence jumpExistence
  white_exists_all jump_exists_all)
open CriticalGeometry.DF5 (PhysicalRate point)
universe w v

/-- A return exponent at the unit point mass, as in scaling. -/
def ReturnAt (α γ ρ : ℝ) : Prop :=
  ∃ (Ω : Type w) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (_ : F.IsRightContinuous)
    (_ : F.IsComplete P) (X : Paths.Process Ω) (u : Paths.Field Ω),
    ((α = 2 ∧ ∃ W : WhiteNoise P F, Gaussian.Solution W γ point X u) ∨
      ∃ a : Stable.Index, α = a.val ∧ ∃ d : Stable.MarkedPRM a P F,
        Stable.LocalSolution d γ point X u) ∧
    PhysicalRate P X (powerIndex α γ) ρ

theorem power_scaling (α γ : ℝ) : powerIndex α γ = SHEClosed.Joint.scaling α γ := rfl

variable {α γ : ℝ}

/-- Existence from every nonzero start with the fixed-time density field
comes from the actual power existence theorems. -/
theorem power_starts (ha : RootAux.Admissible α γ) :
    (α = 2 ∧ whiteExistence.{w} γ) ∨
    ∃ a : Stable.Index, α = a.val ∧ jumpExistence.{w} a γ := by
  by_cases h : α = 2
  · subst α
    exact Or.inl ⟨rfl,white_exists_all ⟨ha.power,ha.sub⟩⟩
  let a : Stable.Index := ⟨α,ha.lower,lt_of_le_of_ne ha.upper h⟩
  exact Or.inr ⟨a,rfl,jump_exists_all ⟨ha.power,ha.sub⟩⟩

/-- All sequence and exponent conditions of sample-data. The strict
bounds on ρ below are hypotheses of that convention. -/
structure Sampling (S : ℕ → Trial.{v} α γ) where
  adm : RootAux.Admissible α γ
  ρ : ℝ
  σ : ℝ
  b : ℝ
  rate : ReturnAt.{w} α γ ρ
  rho : ρ ∈ Ioo (0:ℝ) (1/2)
  index : powerIndex α γ + ρ < 1
  sigma : σ ∈ Ioo (0:ℝ) ρ
  gap : 2*σ + powerIndex α γ/2 < 1
  bpos : 0 < b
  bLow : b/(powerIndex α γ+1/2) - (powerIndex α γ+1/2) - 1 + σ > 0
  bHigh : 1/2 - b*(1-1/(powerIndex α γ+1/2)) > 0
  Cstar : ℝ
  G : ℝ
  K : ℕ → ℝ
  Cpos : 0 < Cstar
  Gpos : 0 < G
  increasing : Monotone K
  diverges : Tendsto K atTop atTop
  small : Tendsto (fun n => (S n).m) atTop (𝓝 0)
  starts : ∀ n, (∫ y, heatKernel 64 y ∂(S n).μ.toMeasure) ≤ Cstar
  moment : ∀ n, (∫⁻ y : ℝ, ENNReal.ofReal (y^2) ∂((S n).π₀ : Measure ℝ)) ≤
    ENNReal.ofReal Cstar
  entropy : ∀ n, (∫ ω, min (K n)
    (Real.log (ratio (S n).X (S n).Y (S n).m 2 ω)) ∂(S n).Q) < G
  exhaust : HitLimit27.Exhausts (fun n => (S n).b)

theorem grid_ready {S : ℕ → Trial α γ} (data : Sampling S)
    {D₀ : ℝ} (hd : 0 < D₀) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ half N, 3 ≤ i ∧
      1 ≤ visits (unitTime D₀ i) data.b (powerIndex α γ + 1/2) := by
  have ha := data.adm
  have hk := Hit27.index_nonneg ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  have hb : 1 < data.b/(powerIndex α γ+1/2) := by
    linarith only [hk,data.sigma.2,data.rho.2,data.bLow]
  filter_upwards [small_indices 1,usable_grid hd hb] with N h₁ h₂ i hi
  exact ⟨(h₁ i hi).1,h₂ i hi⟩

/-- Original statement with the mass-biased expectation, literal event,
actual dyadic grid and n-first limit. The typed input hanc is L01's
ancestors-proof, specialized to the displayed sampling sequence. -/
theorem localized_ancestor_sum {S : ℕ → Trial.{v} α γ} (data : Sampling S)
    (hanc : Ancestors S) (loss : LossHypothesis S)
    {H₀ D₀ : ℝ} (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀) :
    let k := powerIndex α γ
    let a := k + 1/2
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (∀ i ∈ half N, 3 ≤ i ∧ 1 ≤ visits (unitTime D₀ i) data.b a) ∧
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, c*N - e n ≤
          ∑ i ∈ half N,
            let h := scale i
            let u := h / D₀
            let r := Real.sqrt u
            u^(-a) * ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
              let s₀ := (t-h).toNNReal
              let A := {ω | HeatStart.evolve ((S n).Y s₀ ω) ((2*H₀+4)*u) x ≤ C₂*u^k}
              ∫ ω, A.indicator (piBall (S n) s₀ x r) ω ∂(S n).Q := by
  intro k a
  obtain ⟨C₂,c,hC,hc,h⟩ := localized_conditional hanc loss hH hD
  refine ⟨C₂,c,hC,hc,?_⟩
  filter_upwards [grid_ready data (by linarith : 0 < D₀),h] with N ready low
  exact ⟨ready,low⟩

end Unified.DotTakeover.LocalizedAncestor

import Actual.PowerMarginal
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
open PathSpace Tight Regularity
attribute [local instance] measure_borel measure_countable

/-- Every subsequence admits a further subsequence with a genuine power
solution marginal. The common-law clause is an implication. -/
def TerminalClause (S : Marginal → Prop) (p : ℕ → Marginal) : Prop :=
  (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (q : Marginal),
    StrictMono ψ ∧ S q ∧ Tendsto (fun n => p (φ (ψ n))) atTop (𝓝 q)) ∧
  ∀ q : Marginal, (∀ r, S r → r = q) → Tendsto p atTop (𝓝 q)

theorem terminal_clause {S : Marginal → Prop} {p : ℕ → Marginal}
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ (ψ : ℕ → ℕ) (q : Marginal),
      StrictMono ψ ∧ S q ∧ Tendsto (fun n => p (φ (ψ n))) atTop (𝓝 q)) :
    TerminalClause S p := by
  refine ⟨fun φ hφ => h φ hφ.tendsto_atTop,fun q hq => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,r,_,hr,ht⟩ := h φ hφ
  exact ⟨ψ, hq r hr ▸ ht⟩

theorem TerminalClause.limit {S : Marginal → Prop} {p : ℕ → Marginal}
    (h : TerminalClause S p) {q : Marginal} (ht : Tendsto p atTop (𝓝 q)) : S q := by
  let := readings_inducing.pseudoMetrizableSpace
  obtain ⟨ψ,r,hψ,hr,ht'⟩ := h.1 id strictMono_id
  have he : r = q := tendsto_nhds_unique ht' (ht.comp hψ.tendsto_atTop)
  exact he ▸ hr

variable (μ : FiniteMeasure ℝ) {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

include hj in
theorem stable_laws (D : MarkedPRM δ P F) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (ht : 0 < t) :
    TerminalClause (StableAt δ γ μ t) (fun n => stableLaw D μ hg hg' ht (hp n)) :=
  terminal_clause fun φ hφ => stable_marginal μ (j:=j ∘ φ)
    (fun n => hp (φ n)) (hj.comp hφ) D hg hg' ht

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

include hj in
theorem gaussian_laws (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (hg : 1/(2:ℝ) ≤ γ)
    (hg' : γ < 1) (ht : 0 < t) :
    TerminalClause (GaussianAt γ μ t) (fun n => gaussianLaw (D n) μ hg hg' ht (hp n)) :=
  terminal_clause fun φ hφ => gaussian_marginal μ (j:=j ∘ φ)
    (fun n => hp (φ n)) (hj.comp hφ) (fun n => D (φ n)) hg hg' ht

theorem index_limit : Tendsto (fun n : ℕ => n+2) atTop atTop :=
  tendsto_add_atTop_nat 2

/-- No source or realization input. Index zero means n=2 in the paper. -/
theorem stable_finite_terminal_law (δ : Index) (hg : 1/δ.val ≤ γ)
    (hg' : γ < 1) (ht : 0 < t) :
    TerminalClause (StableAt δ γ μ t)
      (fun n : ℕ => stableLaw (madeDriver δ) μ hg hg' ht (k:=n+2) (Nat.succ_pos _)) :=
  stable_laws μ (j:=fun n => n+2) (fun _ => Nat.succ_pos _) index_limit
    (madeDriver δ) hg hg' ht

theorem gaussian_finite_terminal_law (hg : 1/(2:ℝ) ≤ γ)
    (hg' : γ < 1) (ht : 0 < t) :
    TerminalClause (GaussianAt γ μ t)
      (fun n : ℕ => gaussianLaw (madeDriver auxiliaryIndex) μ hg hg' ht (k:=n+2) (Nat.succ_pos _)) :=
  gaussian_laws μ (j:=fun n => n+2) (fun _ => Nat.succ_pos _) index_limit
    (fun _ => madeDriver auxiliaryIndex) hg hg' ht

end SHEClosed.Actual.Slice

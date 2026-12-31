import Active14
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

variable {b δ L : ℝ} (hl : 0 ≤ L)
local notation "Π₁" => Panel P a b δ L
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable [IsProbabilityMeasure μ] {R : ℝ}
local notation "dV" => boxVol μ D.T R a b

theorem right_two [IsSFiniteKernel D.m]
    (hab : a ≤ b) (σ : ℝ) (φ : Test) (K : ℝ) (hk : 0 ≤ K)
    (mφ : Measurable (lift φ : Point Ω → ℝ))
    (hf : ∀ᵐ p ∂dV, |lift φ p| ≤ K)
    (ver : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (good : ∀ᵐ z ∂ST μ D.T, Good D ρ z) (i : ℕ) :
    Integrable (hv P D ha A ρ i σ φ) dV ∧ Integrable (xv P D ha A ρ i φ) dV := by
  let W := win P D ha
  have hs : Measurable W.s := measurable_fst.comp measurable_fst
  have hh : Measurable (atH a : Point Ω → ℝ) :=
    (posH_meas a).comp (measurable_snd.comp measurable_snd)
  obtain ⟨rn,rs⟩ := P.path_readable D (fun p : Point Ω => p.1.2) (fun p => p.1.1)
    (atH a) (fun p => p.2.1) (fun _ => posH_pos ha _) (by fun_prop) hs hh (by fun_prop)
  have he : MeasurableSet (W.active i) := measurableSet_lt hs (rs i).1
  have mp : Measurable (valPsi P D ha A) := (P.tests_meas A W.now rn).1
  obtain ⟨m₁,m₂⟩ := joint P ha A (R:=R) (b:=b) good
  have mf : AEStronglyMeasurable ((W.active i).indicator (lift φ)) dV :=
    (mφ.indicator he).aestronglyMeasurable
  obtain ⟨B,_,bd⟩ := active_est P ha A (R:=R) hab σ ver good i
  refine ⟨gate_product (W.active i) (lift φ)
      (fun p => -atH a p * hPsi P D ha A ρ p + σ * valPsi P D ha A p)
      K hk hf _ (integrable_const B) (bd.mono fun _ h e => (h e).1) ?_,
    gate_product (W.active i) (lift φ) (fun p => -atH a p / 2 * xxH P D ha A ρ p)
      K hk hf _ (integrable_const B) (bd.mono fun _ h e => (h e).2) ?_⟩
  · exact mf.mul ((hh.neg.aestronglyMeasurable.mul m₁).add
      ((measurable_const (a:=σ)).mul mp).aestronglyMeasurable)
  · exact mf.mul (((hh.neg.div (measurable_const (a:=(2:ℝ)))).aestronglyMeasurable).mul m₂)

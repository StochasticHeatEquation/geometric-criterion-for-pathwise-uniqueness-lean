import Unified.Theory09.ProductLimit

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q B : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {K : ℝ}

omit [IsProbabilityMeasure P] in
theorem adapted_limit [F.IsComplete P] {g : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, StronglyMeasurable[F t] (g n))
    (he : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (Y ω))) :
    StronglyMeasurable[F t] Y := by
  classical
  let E := {ω | Tendsto (fun n => g n ω) atTop (𝓝 (Y ω))}
  have hE : MeasurableSet[F t] E := by
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) MeasurableSet.univ
    filter_upwards [he] with ω h using iff_of_true h trivial
  have hY : Measurable[F t] (E.indicator Y) := by
    let : MeasurableSpace Ω := F t
    apply measurable_of_tendsto_metrizable (fun n => ((hm n).indicator hE).measurable)
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases h : ω ∈ E
    · simp only [indicator_of_mem h]
      exact h
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  apply Measurable.stronglyMeasurable
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hY hA)
  filter_upwards [he] with ω h
  simp only [mem_preimage,indicator_of_mem (show ω ∈ E from h)]

def cashCell (B Q : ℝ≥0 → Ω → ℝ) (l r : ℝ) :=
  B l.toNNReal * (Q r.toNNReal - Q l.toNNReal)

theorem cash_cell (hq : Martingale Q F P) (hb : StronglyAdapted F B)
    (hB : ∀ s, MemLp (B s) 2 P) (hQ : ∀ s, MemLp (Q s) 2 P)
    {l r : ℝ} (hle : l ≤ r) (n : ℕ) :
    StronglyMeasurable[F r.toNNReal] (cells (cashCell B Q) n l r) ∧
    Integrable (cells (cashCell B Q) n l r) P ∧
    ∀ A, MeasurableSet[F l.toNNReal] A → (∫ ω in A, cells (cashCell B Q) n l r ω ∂P) = 0 := by
  induction n generalizing l r with
  | zero =>
    have h := Real.toNNReal_mono hle
    refine ⟨((hb _).mono (F.mono h)).mul ((hq.1 _).sub ((hq.1 _).mono (F.mono h))),
      (orthogonal_step hq hQ (hb _) (hB _) h).1,?_⟩
    intro A hA
    have hj := (orthogonal_step hq hQ ((hb _).indicator hA)
      ((hB _).indicator (F.le _ A hA).nullMeasurableSet) h).2
    rw [cells,cashCell,← integral_indicator (F.le _ A hA)]
    exact (integral_congr_ae (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω])).trans hj
  | succ n ih =>
    have h₁ : l ≤ (l+r)/2 := by linarith
    have h₂ : (l+r)/2 ≤ r := by linarith
    obtain ⟨a,b,c⟩ := ih h₁
    obtain ⟨d,e,f⟩ := ih h₂
    rw [cells]
    refine ⟨(a.mono (F.mono (Real.toNNReal_mono h₂))).add d,b.add e,?_⟩
    intro A hA
    rw [integral_add' b.integrableOn e.integrableOn,c A hA,
      f A (F.mono (Real.toNNReal_mono h₁) A hA),add_zero]

end Unified.Theory09

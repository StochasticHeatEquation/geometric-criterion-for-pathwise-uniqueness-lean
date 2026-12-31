import CMCutField

/-! A zero weight makes both frozen observables zero. Only the strictly
positive branch needs a start in the boxed set. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open DS5.Box
open DS5.Freeze (Averaged)
variable {G Ξ : Type*} [MeasurableSpace G] [MeasurableSpace Ξ] {g : Ω → G}
  {Z : Ω → Ξ} {f : (G × Ξ) × DS5.Box.XY → ℝ} {c C H : ℝ} {E : Set Ω}

def CutBounds (P : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0)
    (E : Set Ω) (v : Ω × DS5.Box.XY → ℝ) (q c H : ℝ) : Prop :=
  Integrable v (P.prod DS5.Box.area) ∧
  Integrable (fun p => (v p)^q) (P.prod DS5.Box.area) ∧
  ∀ᵐ ω ∂P, ω ∈ E →
    c ≤ P[DS5.Box.mean v | F s] ω ∧ P[DS5.Box.mean (fun p => (v p)^q) | F s] ω ≤ H

theorem cut_pair (mg : Measurable[F s] g) (mz : Measurable Z)
    (hi : Indep (F s) (MeasurableSpace.comap Z inferInstance) P)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hc : 0 ≤ c) (hc' : c ≤ C) (hH : 0 ≤ H) (hq : 0 < q)
    (off : ∀ ω, ω ∉ E → frozenField f Z (g ω) = 0)
    (hb : ∀ᵐ ω ∂P, ω ∈ E →
      Averaged P (frozenField f Z (g ω)) c C ∧
      Averaged P (fun p => (frozenField f Z (g ω) p)^q) 0 H) :
    CutBounds P F s E (atCutField f Z g) q c H := by
  let v := fun p => (f p)^q
  have h : ∀ᵐ ω ∂P, Averaged P (frozenField f Z (g ω)) 0 C ∧
      Averaged P (frozenField v Z (g ω)) 0 H := by
    filter_upwards [hb] with ω hω
    by_cases he : ω ∈ E
    · obtain ⟨⟨i,j,k⟩,p⟩ := hω he
      exact ⟨⟨i,hc.trans j,k⟩,p⟩
    · have h1 := off ω he
      have h2 : frozenField v Z (g ω) = 0 := by
        change (fun p => (frozenField f Z (g ω) p)^q) = 0
        rw [h1]
        exact funext fun _ => Real.zero_rpow hq.ne'
      rw [h1,h2]
      simp [Averaged,DS5.Box.mean,hc.trans hc',hH]
  obtain ⟨i,j⟩ := cut_expectation mg mz hi mf hf (h.mono (fun _ a => a.1))
  obtain ⟨i',j'⟩ := cut_expectation mg mz hi (mf.pow_const q)
    (fun p => Real.rpow_nonneg (hf p) _) (h.mono (fun _ a => a.2))
  refine ⟨i,i',?_⟩
  filter_upwards [hb,j,j'] with ω hω e e' he
  exact ⟨(hω he).1.2.1.trans_eq e.symm,e'.le.trans (hω he).2.2.2⟩

end DotCM.Mix
#check @DotCM.Mix.cut_pair
#print axioms DotCM.Mix.cut_pair

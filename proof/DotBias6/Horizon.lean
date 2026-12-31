import DotBias6.Compensator
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {τ : ℕ → Ω → ℝ≥0} {b : Ω × Point → ℝ}

variable (D : MarkedPRM a P F) [F.IsComplete P]

/-- No values of Z strictly after T enter the martingale or path hypotheses. -/
theorem compensator_through {R : Ω → ℝ≥0 → ℝ → ℝ}
    (ha : ∀ t ≤ T, StronglyMeasurable[F t] (Z t))
    (hi : Integrable (Z T) P)
    (hm : ∀ s t, s ≤ t → t ≤ T → P[Z t | F s] =ᵐ[P] Z s)
    (hn : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ Z t ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z (min t T) ω))
    (hR : Measurable[F.predictable.prod (borel ℝ)]
      (fun x : (ℝ≥0 × Ω) × ℝ => R x.1.2 x.1.1 x.2))
    (hR0 : ∀ ω t y, 0 ≤ R ω t y)
    (ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hex : ∀ᵐ ω ∂law P Z T, ∀ t < T, ∃ n, t ≤ τ n ω)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      p.1 ≤ τ n ω → 0 < Function.leftLim (fun t => Z t ω) p.1 →
      Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1 + p.2.2 * R ω p.1 p.2.1)) :
    let Q := law P Z T
    IsProbabilityMeasure Q ∧ ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
      Measurable[F.predictable.prod inferInstance] f →
      AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T)) := by
  let V := fun t => Z (min t T)
  have hv : Martingale V F P := by
    refine ⟨fun t => (ha _ (min_le_right t T)).mono (F.mono (min_le_left ..)),?_⟩
    intro s t hst
    unfold V
    rcases le_total s T with hs|hs
    · rw [min_eq_left hs]
      exact hm s (min t T) (le_min hst hs) (min_le_right ..)
    · rw [min_eq_right hs,min_eq_right (hs.trans hst)]
      exact EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (F.le s) ((ha T le_rfl).mono (F.mono hs)) hi)
  have he : law P Z T = law P V T := by simp [law,V]
  rw [he] at hex ⊢
  refine biased_poisson_compensator D hv (hn.mono fun ω hw t => hw _ (min_le_right ..))
    (h0.mono fun ω hw => by simpa [V] using hw) hc hR hR0 ht hex ?_
  intro n
  filter_upwards [hj n,hc] with ω hw hc' p hp ht0 hT hτ hpos
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
  have hl : Function.leftLim (fun t => Z t ω) p.1 = Function.leftLim (fun t => V t ω) p.1 := by
    apply leftLim_eq_of_tendsto
    apply (hc'.tendsto_nhdsLT_leftLim p.1).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [min_eq_left ((show t < p.1 from ht').le.trans hT)]
  change Z (min p.1 T) ω = _
  rw [min_eq_left hT,← hl]
  exact hw p hp ht0 hT hτ (hl.symm ▸ hpos)

#check @compensator_through
#print axioms compensator_through
end DotBias6

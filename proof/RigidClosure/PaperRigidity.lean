import RigidClosure.OriginalSpectralInputs

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law}

/-- A real supremum equal to one cannot have arisen from an empty
or unbounded set of ratios. -/
theorem unit_ratio_lub
    (unit : (⨆ μ : Local17.Physical.State, Φ μ.val / wide μ.val) = 1) :
    IsLUB (range fun μ : Local17.Physical.State => Φ μ.val / wide μ.val) 1 := by
  let A := range fun μ : Local17.Physical.State => Φ μ.val / wide μ.val
  have top : sSup A = (1:ℝ) := unit
  have nz : sSup A ≠ sSup (∅ : Set ℝ) := by
    rw [top,Real.sSup_empty]
    exact one_ne_zero
  have ha : A.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (fun h => nz (congrArg sSup h))
  have hb : BddAbove A := by
    by_contra h
    exact nz (csSup_of_not_bddAbove h)
  have lub := isLUB_csSup ha hb
  rw [top] at lub
  exact lub

theorem box_lower_of_inf (hn : ∀ μ, 0 ≤ Φ μ)
    (lo : ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      0 < sInf (Φ '' {μ | inBox y μ})) :
    ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      ∃ a : ℝ, 0 < a ∧ ∀ μ, inBox y μ → a ≤ Φ μ := by
  intro y hy occ
  have bound : BddBelow (Φ '' {μ | inBox y μ}) := by
    refine ⟨0,?_⟩
    rintro _ ⟨μ,_,rfl⟩
    exact hn μ
  exact ⟨_,lo y hy occ,fun μ hμ => csInf_le bound ⟨μ,hμ,rfl⟩⟩

/-- The original spectral proposition is used only through its
strict exponent, measurable normalized function, nonempty-box lower
bounds, eigenfunction equation and levelwise vague continuity. -/
theorem rigid_from_paper_spectrum (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ) (h0 : Φ 0 = 0)
    (hn : ∀ μ, 0 ≤ Φ μ)
    (unit : (⨆ μ : Local17.Physical.State, Φ μ.val / wide μ.val) = 1)
    (lo : ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      0 < sInf (Φ '' {μ | inBox y μ}))
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (loc : ∀ L : ℝ, 0 < L → ∃ g : Measure ℝ → ℝ,
      (∀ μ : FM, moment μ 128 ≤ L → g μ = Φ μ) ∧
      ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
        (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
        (∀ n, withinY (q n) L) → withinY μ L → realVague q μ →
        Tendsto (fun n => g (q n)) atTop (𝓝 (g μ)))
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : Pair.{v} i γ L, 0 ≤ D Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → Pair.{v} i γ L,
      Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) :=
  rigid_of_original_spectrum hg hr hm h0 hn (unit_ratio_lub unit)
    (box_lower_of_inf hn lo) eig loc hl ht

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.unit_ratio_lub
#print axioms Unified.JointTransport.Rigidity.unit_ratio_lub
#check @Unified.JointTransport.Rigidity.box_lower_of_inf
#print axioms Unified.JointTransport.Rigidity.box_lower_of_inf
#check @Unified.JointTransport.Rigidity.rigid_from_paper_spectrum
#print axioms Unified.JointTransport.Rigidity.rigid_from_paper_spectrum

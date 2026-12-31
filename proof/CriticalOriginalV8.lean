import CriticalPaperV8

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw orderedAlpha orderedKernel)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEUnified

universe w z v q
set_option maxHeartbeats 2500000
set_option maxRecDepth 3400

variable {α γ k ρ σ : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

/-- The same spectral tuple supplies both exponents and the error estimate.
The carrier of a return witness may differ from either of the other carriers. -/
theorem paper_conclusions (p : PaperWitness.{z} α γ K ρ Φ G) :
    ρ ∈ Ioo (0:ℝ) (1/2) ∧ ReturnExponent.{v} α γ ρ ∧
    BoundaryExponent.{q} α γ ρ ∧ Integrated.{w} α γ ρ :=
  ⟨p.2.2.2.1.1, paper_return p, paper_boundary p, paper_integrated p⟩

/-- Every actual witness, including both endpoint branches, suffices directly.
No separate hypothesis about either exponent or about local error occurs. -/
theorem paper_critical (p : PaperWitness.{z} α γ K ρ Φ G)
    (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  unique_of_integrated threshold (paper_integrated p)

/-- At the physical kernel use the very witness from the V62 fixed theorem.
Any hypothesized return exponent agrees with this one. -/
theorem fixed_exponents (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{z} i hg
    ∃ (ρ : ℝ) (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{z} (orderedAlpha i) γ K ρ Φ G ∧
      ρ ∈ Ioo (0:ℝ) (1/2) ∧ ReturnExponent.{v} (orderedAlpha i) γ ρ ∧
      BoundaryExponent.{q} (orderedAlpha i) γ ρ ∧
      (∀ σ : ℝ, ReturnExponent.{v} (orderedAlpha i) γ σ ↔ σ = ρ) ∧
      Integrated.{w} (orderedAlpha i) γ ρ ∧
      (1 ≤ powerIndex (orderedAlpha i) γ + ρ →
        ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} (orderedAlpha i) γ μ) := by
  intro K
  obtain ⟨ρ,Φ,G,p,_⟩ := SpectralV11.fixed.{z} i hg
  exact ⟨ρ,Φ,G,p,p.2.2.2.1.1,paper_return p,paper_boundary p,
    fun _ => paper_return_iff p,paper_integrated p,paper_critical p⟩

/-- Identify the actual spectral tuple at the *given* return exponent.
No independent second exponent is passed to the dimension or error proofs. -/
theorem spectrum_at_return (ha : Admissible α γ) (ret : ReturnExponent.{v} α γ ρ) :
    ∃ (K : Law) (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{z} α γ K ρ Φ G ∧ ρ ∈ Ioo (0:ℝ) (1/2) ∧
      ReturnExponent.{v} α γ ρ ∧ BoundaryExponent.{q} α γ ρ ∧ Integrated.{w} α γ ρ := by
  obtain ⟨K,σ,Φ,G,p,_⟩ := L14Increment.strict_spectrum.{z}
    (α:=α) (γ:=γ) ⟨ha.lower,ha.upper⟩ ⟨ha.power,ha.sub⟩
  have h : ρ = σ := (paper_return_iff p).mp ret
  subst σ
  exact ⟨K,Φ,G,p,paper_conclusions p⟩

/-- The return condition already forces the boundary and integrated-error
conclusions at precisely the same exponent. -/
theorem return_consequences (ha : Admissible α γ) (ret : ReturnExponent.{v} α γ ρ) :
    ρ ∈ Ioo (0:ℝ) (1/2) ∧ BoundaryExponent.{q} α γ ρ ∧ Integrated.{w} α γ ρ := by
  obtain ⟨_,_,_,_,hr,_,bd,err⟩ := spectrum_at_return.{w,0,v,q} ha ret
  exact ⟨hr,bd,err⟩

theorem critical_from_return (ha : Admissible α γ) (ret : ReturnExponent.{v} α γ ρ)
    (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  unique_of_integrated threshold (return_consequences.{w,v,0} ha ret).2.2

/-- The literal V8 critical-proof. The range and boundary premises are
retained, although the previous theorem shows that they follow from ret. -/
theorem critical_original (ha : Admissible α γ)
    (_range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} α γ ρ)
    (_boundary : BoundaryExponent.{q} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  critical_from_return ha ret threshold

/-- The white driver predicate on the full admissible power range. -/
theorem original_white (hg : 1/2 ≤ γ ∧ γ < 1)
    (range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} 2 γ ρ)
    (boundary : BoundaryExponent.{q} 2 γ ρ) (threshold : 1 ≤ powerIndex 2 γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → Gaussian.PathwiseUnique.{w} γ μ := by
  have ha : Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  exact fun μ hm => to_white (critical_original ha range ret boundary threshold μ hm)

/-- The marked PRM predicate, including both local and equivalent formulations. -/
theorem original_marked (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} a.val γ ρ)
    (boundary : BoundaryExponent.{q} a.val γ ρ) (threshold : 1 ≤ powerIndex a.val γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → Stable.SameNoise.{w} a γ μ true ∧ Stable.SameNoise.{w} a γ μ false := by
  have ha : Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg.1,hg.2⟩
  exact fun μ hm => to_jump a (critical_original ha range ret boundary threshold μ hm)

/-- Equality in the critical inequality is included. -/
theorem original_equality (ha : Admissible α γ) (ret : ReturnExponent.{v} α γ ρ)
    (eq : powerIndex α γ + ρ = 1) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  critical_from_return ha ret eq.ge

/-- A real number fixed by the V62 physical kernel, with no dependence
on the solution, underlying probability space or time. -/
def actualRho (i : Option Stable.Index) (γ : ℝ) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) : ℝ :=
  Classical.choose (SpectralV11.fixed.{0} i hg)

theorem actualRho_spec (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (Φ : FM → ℝ) (G : Measure ℝ → ℝ), PaperWitness.{0} (orderedAlpha i) γ
      (orderedKernel.{0} i hg) (actualRho i γ hg) Φ G := by
  obtain ⟨Φ,G,p,_⟩ := Classical.choose_spec (SpectralV11.fixed.{0} i hg)
  exact ⟨Φ,G,p⟩

/-- This canonical exponent is uniquely determined even if the spectral
construction, carrier or realization used for the probe is changed. -/
theorem actualRho_iff (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    ReturnExponent.{v} (orderedAlpha i) γ ρ ↔ ρ = actualRho i γ hg := by
  obtain ⟨_,_,p⟩ := actualRho_spec i hg
  exact paper_return_iff p

theorem actual_exponents (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    actualRho i γ hg ∈ Ioo (0:ℝ) (1/2) ∧
      ReturnExponent.{v} (orderedAlpha i) γ (actualRho i γ hg) ∧
      BoundaryExponent.{q} (orderedAlpha i) γ (actualRho i γ hg) := by
  obtain ⟨_,_,p⟩ := actualRho_spec i hg
  exact ⟨p.2.2.2.1.1,paper_return p,paper_boundary p⟩

/-- For the actual exponent the sole condition left is the inclusive
critical inequality. Both common-noise equations are covered. -/
theorem actual_critical (i : Option Stable.Index) (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (crit : 1 ≤ powerIndex (orderedAlpha i) γ + actualRho i γ hg) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} (orderedAlpha i) γ μ := by
  obtain ⟨_,_,p⟩ := actualRho_spec i hg
  exact paper_critical p crit

/-- The dimension threshold in the original normalization. -/
theorem actual_dimension_threshold (i : Option Stable.Index)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (crit : 1 - 2 * actualRho i γ hg ≤
      (3 - orderedAlpha i) / (orderedAlpha i * (1 - γ)) - 1) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} (orderedAlpha i) γ μ := by
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
    cases i with
    | none => exact ⟨by change (1:ℝ) < 2; norm_num,le_rfl⟩
    | some a => exact ⟨a.property.1,a.property.2.le⟩
  exact actual_critical i hg ((CriticalGeometry.threshold ha.1 ha.2 hg.1 hg.2).mp crit)

end CriticalGeometry.V8Critical

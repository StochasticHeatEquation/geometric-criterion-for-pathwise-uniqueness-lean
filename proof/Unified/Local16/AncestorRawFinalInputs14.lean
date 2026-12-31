import Unified.Local16.AncestorCeilSequence14
import Unified.DotTakeover.Ancestor.RawPhysicalShort30

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

theorem pathF_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Paths.Process Ω) (T : ℝ≥0) (J : Set ℝ) (ζ : ℝ) :
    Unified.AncestorPhysical30.pathF P Z T J ζ = ∫ w, payoff J ζ (Z T w) ∂P := by
  unfold Unified.AncestorPhysical30.pathF payoff
  simp only [neg_div]

theorem initial_measure_eq (p : FM × FM) (M : ℝ) (π₀ : FM)
    (hp : p.2 = p.1 + M.toNNReal • π₀) :
    p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀.toMeasure := by
  rw [hp,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul]
  rfl

def coarseRadius (α γ : ℝ) := 3 + Real.sqrt (24*(2/(α-α*γ)))

/-- Coarse lower bound, chosen uniformly over all actual physical
Gaussian/stable pairs and all original dyadic terminal tests. -/
theorem coarse_ancestor_actual {α γ H C₀ B : ℝ} (A : RootAux.Admissible α γ)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∀ b : Fixed α,
      b.ξ ≤ terminalScale (powerIndex α γ+1/2) N →
      Icc (-(coarseRadius α γ)) (coarseRadius α γ) ⊆ b.A →
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {d : ClockRoot.Driver P F α} (p : FM × FM) (π₀ : FM),
      (∫ x, heatKernel H x ∂p.1.toMeasure) ≤ C₀ →
      IsProbabilityMeasure π₀.toMeasure → Integrable (fun x : ℝ => x^2) π₀.toMeasure →
      (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
      ∀ M : ℝ, 0 < M → M ≤ 1 → p.2 = p.1 + M.toNNReal • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y|≤1 →
      let ζ := terminalScale (powerIndex α γ+1/2) N
      c ≤ ((∫ w, payoff (Metric.ball y (r N)) ζ (Y t w) ∂P) -
        (∫ w, payoff (Metric.ball y (r N)) ζ (X t w) ∂P))/M := by
  obtain ⟨c,hc,inc⟩ := Unified.AncestorPhysical30.raw_coarse.{0}
    ⟨A.lower,A.upper⟩ ⟨A.power,A.sub⟩ hH hC₀ hB
  refine ⟨c,hc,?_⟩
  intro N b hξ hD Ω m P pr F cp rc d p π₀ hp₁ hpπ hI hMom M hM hM' hp X Y u v hX hY t ht ht' y hy ζ
  have hg := terminal_test_geometry A N hy
  have hX' : SchemePath d b.scheme γ (p.1+M.toNNReal • π₀) X u := by rwa [← hp]
  have H := inc b t ht ht' Ω P F d p.1 π₀ hp₁ hpπ hI hMom
    (Metric.ball y (r N)) measurableSet_ball hg.2.1 ζ M hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
    hM hM' hξ hD X Y u v hX' hY
  rw [pathF_eq,pathF_eq] at H
  exact H

/-- The exact physical original short-Laplace bound at any of the
ancestor cuts, with the uniform center and starting-measure range. -/
def PhysicalGridBound (α γ C : ℝ) (b : Fixed α) (N : ℕ) (I : Finset ℕ) (e : ℝ) : Prop :=
  ∀ i ∈ I, ∀ y : ℝ, |y| ≤ 1 →
    OrdinaryShort α γ b (Metric.ball y (r N)) (terminalScale (powerIndex α γ+1/2) N)
      (h i).toNNReal (C*(h i)^(-(powerIndex α γ+1/2))) e

/-- A single true leading constant, selected before every fixed grid.
For any error e>0 choose a common regularization threshold for all its
cuts, all physical starts and centers. This is the actual L30 short
theorem, not an assumption of absolute or relative convergence. -/
theorem physical_short_thresholds {α γ : ℝ} (A : RootAux.Admissible α γ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N : ℕ) (I : Finset ℕ) (e : ℝ), 0 < e →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ b : Fixed α,
        b.ξ ≤ ξ → Icc (-R) R ⊆ b.A → PhysicalGridBound α γ C b N I e := by
  classical
  obtain ⟨C,hC,hcut⟩ := Unified.AncestorPhysical30.raw_short.{0}
    ⟨A.lower,A.upper⟩ ⟨A.power,A.sub⟩
  refine ⟨C,hC,?_⟩
  intro N I e he
  induction I using Finset.induction_on with
  | empty => exact ⟨1,1,by norm_num,by norm_num,fun b _ _ i hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert i I hi ih =>
    obtain ⟨ξ,R,hξ,hR,hold⟩ := ih
    let ζ := terminalScale (powerIndex α γ+1/2) N
    obtain ⟨ξ',R',hξ',hR',hnew⟩ := hcut (h i).toNNReal (dyadic_pos i) 2 ζ e (terminalScale_pos _ _) he
    refine ⟨min ξ ξ',max R R',lt_min hξ hξ',hR.trans_le (le_max_left _ _),?_⟩
    intro b hb hD j hj y hy
    have hsmall : b.ξ ≤ ξ := hb.trans (min_le_left _ _)
    have hbig : Icc (-R) R ⊆ b.A :=
      (Icc_subset_Icc (neg_le_neg (le_max_left R R')) (le_max_left _ _)).trans hD
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have hb' : b.ξ ≤ ξ' := hb.trans (min_le_right _ _)
      have hD' : Icc (-R') R' ⊆ b.A :=
        (Icc_subset_Icc (neg_le_neg (le_max_right R R')) (le_max_right _ _)).trans hD
      have hg := terminal_test_geometry A N hy
      intro Ω m P pr F cp rc d μ ν X Y u v hY hX
      have H := (hnew b hb' hD' Ω P F d _ measurableSet_ball hg.2.1 μ ν X Y u v hX hY).2
      rw [pathF_eq,pathF_eq,← Unified.Laplace30.ShortTransfer.power_eq,Real.coe_toNNReal _ (hp _).le] at H
      exact H
    · intro Ω m P pr F cp rc d μ ν X Y u v hY hX
      exact hold b hsmall hbig j hj y hy (d:=d) μ ν hY hX

#print axioms pathF_eq
#print axioms initial_measure_eq
#print axioms coarse_ancestor_actual
#print axioms physical_short_thresholds
end Unified.Local16.Ancestor14

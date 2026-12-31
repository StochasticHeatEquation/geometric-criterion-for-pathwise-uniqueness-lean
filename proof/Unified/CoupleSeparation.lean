import Unified.CouplePair

/-! The variance-to-separation implication on a realization admitting
a standard Borel core. The time, observable, filtration and solutions
in the conclusions are those of the manuscript. -/
universe v
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω : Type v} {Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}


def detected (P : Measure Ω) (N : MeasurableSpace Ω) (Z : Paths.Process Ω) : Prop :=
  0 < ∫ ω, condVar N (fun ω => Real.arctan ((Z 2 ω).mass : ℝ)) P ω ∂P

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem Joining.mass_separated (j : Joining P N Q X Y) (ha : Adapted F Z)
    (hp : detected P N Z) :
    0 < Q {z | (Z 2 (X z)).mass ≠ (Z 2 (Y z)).mass} := by
  have hm := Clock.measurable_mass.comp ((ha 2).mono (F.le 2) le_rfl)
  unfold detected at hp
  rw [condVar,integral_condExp j.le] at hp
  simpa only [ne_eq,NNReal.coe_inj] using
    mass_gap j.le j.left j.right j.rect (fun ω => ((Z 2 ω).mass : ℝ)) hm hp

def WhiteSeparation (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∃ (T : Type v) (d : MeasurableSpace T) (M : Measure T) (_ : IsProbabilityMeasure M)
    (G : Filtration ℝ≥0 d) (_ : G.IsRightContinuous) (_ : G.IsComplete M) (V : WhiteNoise M G)
    (A B : Paths.Process T) (x y : Paths.Field T),
    Gaussian.Solution V γ μ A x ∧ Gaussian.Solution V γ μ B y ∧
    0 < M {z | (A 2 z).mass ≠ (B 2 z).mass}

def JumpSeparation (a : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∃ (T : Type v) (d : MeasurableSpace T) (M : Measure T) (_ : IsProbabilityMeasure M)
    (G : Filtration ℝ≥0 d) (_ : G.IsRightContinuous) (_ : G.IsComplete M) (V : MarkedPRM a M G)
    (A B : Paths.Process T) (x y : Paths.Field T),
    LocalSolution V γ μ A x ∧ LocalSolution V γ μ B y ∧
    0 < M {z | (A 2 z).mass ≠ (B 2 z).mass}

theorem white_variance (hc : Core P) (h : Gaussian.Solution W γ μ Z u)
    (hp : detected P (whiteInput W) Z) : WhiteSeparation.{v} γ μ := by
  obtain ⟨T,d,M,hm,hc',f,g,j⟩ := joining_exists (whiteInput_le W) hc
  exact ⟨T,d,M,hm,j.joint F,inferInstance,inferInstance,sharedWhite W j,_,_,_,_,
    (white_pair j h).1,(white_pair j h).2,j.mass_separated h.paths.adapted hp⟩

theorem jump_variance (hc : Core P) (h : LocalSolution D γ μ Z u)
    (hp : detected P (jumpInput D) Z) : JumpSeparation.{v} a γ μ := by
  obtain ⟨T,d,M,hm,hc',f,g,j⟩ := joining_exists (jumpInput_le D) hc
  exact ⟨T,d,M,hm,j.joint F,inferInstance,inferInstance,sharedJump D j,_,_,_,_,
    (jump_pair j h).1,(jump_pair j h).2,j.mass_separated h.paths.adapted hp⟩

def JumpPathwiseUnique (a : Index) (γ : ℝ) (μ : FiniteMeasure ℝ) : Prop :=
  ∀ {T : Type v} [d : MeasurableSpace T] {M : Measure T} [IsProbabilityMeasure M]
    {G : Filtration ℝ≥0 d} [G.IsRightContinuous] [G.IsComplete M] (V : MarkedPRM a M G)
    {A B : Paths.Process T} {x y : Paths.Field T},
    LocalSolution V γ μ A x → LocalSolution V γ μ B y → ∀ᵐ z ∂M, ∀ t, A t z = B t z

theorem WhiteSeparation.not_unique (h : WhiteSeparation.{v} γ μ) :
    ¬Gaussian.PathwiseUnique.{v} γ μ := by
  obtain ⟨T,d,M,hm,G,hr,hc,V,A,B,x,y,hA,hB,hp⟩ := h
  exact fun hU => hp.ne' (ae_iff.mp ((hU V hA hB).mono fun z hz =>
    congrArg FiniteMeasure.mass (hz 2)))

theorem JumpSeparation.not_unique (h : JumpSeparation.{v} a γ μ) :
    ¬JumpPathwiseUnique.{v} a γ μ := by
  obtain ⟨T,d,M,hm,G,hr,hc,V,A,B,x,y,hA,hB,hp⟩ := h
  exact fun hU => hp.ne' (ae_iff.mp ((hU V hA hB).mono fun z hz =>
    congrArg FiniteMeasure.mass (hz 2)))

end Unified.Couple

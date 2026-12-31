import G19OrderedFull

/- The conclusions are the exact unfolded bodies of L15 LayerAt,
TestDriver and TriangleAt. Use the canonical G19 declarations once. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open SHEUnified.Group19.Triangle
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.Group19.Triangle.L15Bridge
local notation "FM" => FiniteMeasure ℝ
set_option maxHeartbeats 1000000
variable {α γ : ℝ}

theorem layer_at (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ν δ : FM) :
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (U Z : Paths.Process S) (u z : Paths.Field S),
    (α = 2 ∧ ∃ W B : WhiteNoise P F,
      whitePair W B ∧ Gaussian.WeakSolution W γ ν U u ∧
      Paths.WeakData P F 2 δ Z z ∧
      ∃ pg : Paths.PredictableField F.predictable (source 2 γ u z),
        ∀ f, ∀ hf : Gaussian.IsTest f,
          Gaussian.WeakIdentity B 1 δ Z (source 2 γ u z) pg f hf) ∨
    (∃ a : Stable.Index, α = a.val ∧ ∃ D B : Stable.MarkedPRM a P F,
      markedPair D B ∧ Stable.LocalWeakSolution D γ ν U u ∧
      Paths.WeakData P F a.val δ Z z ∧
      ∀ f, Gaussian.IsTest f → Stable.LocalIdentity B 1 δ Z (source a.val γ u z) f) := by
  by_cases e : α = 2
  · subst α
    obtain ⟨c⟩ := white_full_actual hg ν δ
    letI := c.m
    letI := c.pr
    letI := c.rc
    letI := c.ic
    obtain ⟨W,B,A,h⟩ := c.actual
    exact ⟨c.Ω,c.m,c.P,c.pr,c.F,c.rc,c.ic,c.U,c.V,c.u,c.v,
      Or.inl ⟨rfl,W,B,h.pair,h.lower,h.paths,h.increment⟩⟩
  · let a : Stable.Index := ⟨α,ha.1,lt_of_le_of_ne ha.2 e⟩
    obtain ⟨c⟩ := marked_full_actual a hg ν δ
    letI := c.m
    letI := c.pr
    letI := c.rc
    letI := c.ic
    obtain ⟨D,B,A,h⟩ := c.actual
    exact ⟨c.Ω,c.m,c.P,c.pr,c.F,c.rc,c.ic,c.U,c.V,c.u,c.v,
      Or.inr ⟨a,rfl,D,B,h.pair,h.lower,h.paths,h.increment⟩⟩

theorem test_driver (hg : 1/α ≤ γ) :
  ∀ {S : Type} [m : MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (u z : Paths.Field S), Paths.PredictableField F.predictable u →
    Paths.PredictableField F.predictable z →
    (α = 2 → ∀ W B : WhiteNoise P F, whitePair W B →
      ∃ A : WhiteNoise P F, WhiteSubstitution W B A γ u z) ∧
    (∀ a : Stable.Index, α = a.val → ∀ D B : Stable.MarkedPRM a P F, markedPair D B →
      ∃ A : Stable.MarkedPRM a P F, MarkedSubstitution D B A γ u z) := by
  intro S m P ip F fc fr u z pu pz
  constructor
  · intro he W B pair
    have g : 1/(2:ℝ) ≤ γ := he ▸ hg
    have w := concrete_weights (by norm_num : (0:ℝ) < 2) g pu pz
    exact ⟨rotatedWhite pair w,white_substitution g pu pz (rotation_actual pair w)⟩
  · intro a he D B pair
    have g : 1/a.val ≤ γ := he ▸ hg
    have w := concrete_weights (zero_lt_one.trans a.property.1) g pu pz
    obtain ⟨A,_,rescale⟩ := normalized_rescaling pair w
    exact ⟨A,marked_substitution g pu pz rescale⟩

theorem triangle_at (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (ν δ : FM) :
  ∃ (S : Type) (m : MeasurableSpace S) (P : Measure S) (_ : IsProbabilityMeasure P)
    (F : Filtration ℝ≥0 m) (_ : F.IsRightContinuous) (_ : F.IsComplete P)
    (U Z : Paths.Process S) (u z : Paths.Field S),
    (α = 2 ∧ ∃ W B A : WhiteNoise P F, WhiteOutput W B A γ ν δ U Z u z) ∨
    (∃ a : Stable.Index, α = a.val ∧ ∃ D B A : Stable.MarkedPRM a P F,
      MarkedOutput D B A γ ν δ U Z u z) := by
  by_cases e : α = 2
  · subst α
    obtain ⟨c⟩ := white_full_actual hg ν δ
    letI := c.m
    letI := c.pr
    letI := c.rc
    letI := c.ic
    obtain ⟨W,B,A,h⟩ := c.actual
    exact ⟨c.Ω,c.m,c.P,c.pr,c.F,c.rc,c.ic,c.U,c.V,c.u,c.v,
      Or.inl ⟨rfl,W,B,A,h⟩⟩
  · let a : Stable.Index := ⟨α,ha.1,lt_of_le_of_ne ha.2 e⟩
    obtain ⟨c⟩ := marked_full_actual a hg ν δ
    letI := c.m
    letI := c.pr
    letI := c.rc
    letI := c.ic
    obtain ⟨D,B,A,h⟩ := c.actual
    exact ⟨c.Ω,c.m,c.P,c.pr,c.F,c.rc,c.ic,c.U,c.V,c.u,c.v,
      Or.inr ⟨a,rfl,D,B,A,h⟩⟩

end SHEUnified.Group19.Triangle.L15Bridge
end

#check @SHEUnified.Group19.Triangle.L15Bridge.layer_at
#print axioms SHEUnified.Group19.Triangle.L15Bridge.layer_at
#check @SHEUnified.Group19.Triangle.L15Bridge.test_driver
#print axioms SHEUnified.Group19.Triangle.L15Bridge.test_driver
#check @SHEUnified.Group19.Triangle.L15Bridge.triangle_at
#print axioms SHEUnified.Group19.Triangle.L15Bridge.triangle_at

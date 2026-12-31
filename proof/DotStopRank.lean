import DotStopApprox

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {Y : Ω → ℝ}

/-- Same Hilbert carrier and Borel structure as OrderChain.Rank.H. -/
abbrev RankSpace := Lp ℝ 2 (volume : Measure ℝ)
local instance : MeasurableSpace RankSpace := borel RankSpace
local instance : BorelSpace RankSpace := ⟨rfl⟩

theorem rank_read {v : Ω → RankSpace} (right : Measurable[F t] v) (hi : MemLp v 2 P)
    (center : ∀ y : Ω → RankSpace, Measurable[F s] y → MemLp y 2 P →
      ∫ ω, ⟪y ω,v ω⟫ ∂P = 0) (q : RankSpace) :
    Increment F P s t (fun ω => ⟪q,v ω⟫) :=
  projected q right hi center

theorem rank_limit (v : ℕ → Ω → RankSpace) (q : ℕ → RankSpace)
    (right : ∀ j, Measurable[F t] (v j)) (hi : ∀ j, MemLp (v j) 2 P)
    (center : ∀ j, ∀ y : Ω → RankSpace, Measurable[F s] y → MemLp y 2 P →
      ∫ ω, ⟪y ω,v j ω⟫ ∂P = 0)
    (herr : ∀ j, Integrable (fun ω => Y ω - ⟪q j,v j ω⟫) P)
    (hl : Tendsto (fun j => ∫ ω, |Y ω - ⟪q j,v j ω⟫| ∂P) atTop (𝓝 0)) :
    ClosedIncrement F P s t Y :=
  closed_projections v q right hi center herr hl

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end

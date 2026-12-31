import Unified.DotTakeover.G04AssemblyR18
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Iterate.Data
open Progress Recovery Weights SourceR2 ArcTest

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} (D : MarkedPRM j P F) (b : Data)
    {ω : Ω} {r s t : ℝ≥0} {n k : ℕ} {p : Point} {c : ℝ} {μ : Space}

variable [F.IsRightContinuous] [F.IsComplete P]

theorem actual {γ : ℝ}
    (ha : 1 < b.α ∧ b.α ≤ 2) (hγ : 1 / b.α ≤ γ ∧ γ < 1)
    (hj : j.val = b.α * γ) (he : 0 < b.ε ∧ b.ε ≤ 1)
    (hL : 1 + mass b.μ < b.L) (hB : 0 < b.B)
    (hw : GlobalLaw b.α ((Branch.stable j).drift b.ε) b.W) :
    Raw P F b.μ (b.path D) (b.killed D) (b.massTime D) (b.jumps D)
      b.α γ (.stable j) b.ε b.L b.B b.T ∧
    MildAt P b.μ (b.path D) (b.killed D) (b.stop D) (b.jumps D)
      b.α (.stable j) b.ε b.T := by
  have hb : b.good := ⟨zero_lt_one.trans ha.1,he.1,hw.joint⟩
  have h := b.realized D hw hb (by linarith only [hL])
  have paths : ∀ᵐ ω ∂P, IsCadlag (fun t => b.path D t ω) :=
    h.mono fun _ hω => hω.cadlag
  have had := b.path_adapted D hb
  refine ⟨⟨ha,hγ,hj,he,hL,hB,ae_of_all _ (b.path_zero D),had,
    b.killed_pred D hb,paths,b.mass_stop D hb,?_,?_,?_,?_,b.marks_ok D hb,?_,
    b.rate D hb had paths⟩,?_⟩
  · exact h.mono fun _ hω t ht _ => hω.below t bot_le ht
  · exact h.mono fun _ hω t ht _ => hω.cross t bot_le ht
  · exact ae_of_all _ fun _ _ ht => b.killed_after D hb ht
  · filter_upwards [h] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hω.density s.toNNReal ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  · filter_upwards [h] with ω hω
    rw [occ_fuel,← NNReal.coe_zero]
    exact hω.arcs
  intro A hA
  filter_upwards [h] with ω hω
  rw [occ_fuel]
  have eq := hω.mild A hA
  rw [tsub_zero] at eq
  exact eq

end G04.Dual.Iterate.Data

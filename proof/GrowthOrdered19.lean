import GrowthShape19

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
open Unified.Local16 Unified.Local17.Physical
open SHEUnified.Group12
open Unified.QuantZoom
namespace SHEUnified.DC30.Growth19
universe u v w
variable {α γ ρ τ : ℝ} {K : Law} {F : FM → ℝ} {G : Measure ℝ → ℝ}
open Growth15
open Unified.ManyLog (exponentA)

/-- Reuse the same K,z,m0,η,R for unit, fixed and scaled starts. -/
theorem on_witness (ok : RootAux.Admissible α γ)
    (p : PaperWitness.{v} α γ K ρ F G) (hk : powerIndex α γ + ρ < 1)
    (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ)) :
    UnitGain.{u} α γ ∧
    (∀ Cstar g : ℝ, 0 < Cstar → 0 < g →
      ∃ K z : ℝ, 2 < K ∧ 0 < z ∧ z < 1 ∧
        ∀ m0 : ℝ, 0 < m0 → m0 ≤ z → ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
          LogAt.{u} α γ Cstar g K z m0 η R ∧
          UnitAt.{u} α γ Cstar g K z m0 η R ∧
          FixedAt.{u} α γ (powerIndex α γ) Cstar g K z m0 η R ∧
          ∀ c C : ℝ, ScaledAt.{u} α γ (powerIndex α γ) c C Cstar g K z m0 η R) ∧
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, exponentA α γ < H → 0 < ε →
      OriginalWithEvent.{u} α γ c C H ε ∧ WeakGrowth.{u} α γ c C H ε := by
  have g : UnitGain.{u} α γ := unit ok p hk shape
  have logs := Unified.VisitMicro.unit_iff.mp g
  exact ⟨g,fun c r hc hr => log_same_witnesses ok (logs c r hc hr),
    ordered_growth_both ok.lower ok.upper ok.power ok.sub hk logs⟩

theorem ordered_growth
    (shape : Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ))
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{v} α γ ρ) (hk : powerIndex α γ + ρ < 1) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{u} α γ c C H ε ∧ WeakGrowth.{u} α γ c C H ε := by
  have ok : RootAux.Admissible α γ := ⟨ha,hu,hg,hγ⟩
  obtain ⟨_,_,_,p⟩ := paper_of_return ok ret
  exact (on_witness.{u,v} ok p hk shape).2.2

theorem ordered_family (family : ShapeFamily)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{v} α γ ρ) (hk : powerIndex α γ + ρ < 1) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{u} α γ c C H ε ∧ WeakGrowth.{u} α γ c C H ε := by
  have ok : RootAux.Admissible α γ := ⟨ha,hu,hg,hγ⟩
  obtain ⟨_,_,_,p⟩ := paper_of_return ok ret
  exact (on_witness.{u,v} ok p hk (specialize family ok p hk)).2.2

theorem ordered_dual (dual : L29Shape.DualStatement)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{v} α γ ρ) (hk : powerIndex α γ + ρ < 1) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{u} α γ c C H ε ∧ WeakGrowth.{u} α γ c C H ε :=
  ordered_family (family_of_dual dual) ha hu hg hγ ret hk

theorem ordered_low (hl : powerIndex α γ ≤ Real.sqrt (3/2)-1/2)
    (ha : 1 < α) (hu : α ≤ 2) (hg : 1/α ≤ γ) (hγ : γ < 1)
    (ret : ManyLog.Return.{v} α γ ρ) (hk : powerIndex α γ + ρ < 1) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{u} α γ c C H ε ∧ WeakGrowth.{u} α γ c C H ε :=
  ordered_growth (fun h => (not_lt.mpr hl h).elim) ha hu hg hγ ret hk

end SHEUnified.DC30.Growth19
end

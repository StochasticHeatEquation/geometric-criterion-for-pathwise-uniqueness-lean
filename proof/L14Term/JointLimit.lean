import L14Term.Finite
import Group12Main.TerminalSpectral
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal
namespace SHEUnified.L14Term
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ : ℝ} {μ ν : FM}
    {x u : ℕ → ProbabilityMeasure FM} {X U : ProbabilityMeasure FM} {q : ℕ → Coupling}


set_option maxHeartbeats 100000

theorem joint_tight (hx : Tendsto x atTop (𝓝 X)) (hu : Tendsto u atTop (𝓝 U))
    (links : ∀ n, Connects (x n) (u n) (q n)) :
    IsTightMeasureSet (range fun n => (q n).toMeasure.fst) ∧
    IsTightMeasureSet (range fun n => (q n).toMeasure.snd) ∧
    Tendsto (fun n => (q n).map Prod.fst) atTop (𝓝 X) ∧
    Tendsto (fun n => (q n).map Prod.snd) atTop (𝓝 U) := by
  have tx : Tendsto (fun n => (q n).map Prod.fst) atTop (𝓝 X) := by
    rw [show (fun n => (q n).map Prod.fst) = x from funext fun n => (links n).1]
    exact hx
  have tu : Tendsto (fun n => (q n).map Prod.snd) atTop (𝓝 U) := by
    rw [show (fun n => (q n).map Prod.snd) = u from funext fun n => (links n).2.1]
    exact hu
  refine ⟨?_,?_,tx,tu⟩
  · have ht := tight_of_convergent tx
    simp only [ProbabilityMeasure.toMeasure_map] at ht
    exact ht
  · have ht := tight_of_convergent tu
    simp only [ProbabilityMeasure.toMeasure_map] at ht
    exact ht

abbrev along : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem joint_limit (hx : Tendsto x atTop (𝓝 X)) (hu : Tendsto u atTop (𝓝 U))
    (links : ∀ n, Connects (x n) (u n) (q n)) :
    ∃ p : Coupling, Tendsto q along (𝓝 p) ∧ Connects X U p := by
  obtain ⟨tx,tu,h1,h2⟩ := joint_tight hx hu links
  obtain ⟨p,hp⟩ := limit_exists q tx tu
  refine ⟨p,hp,?_,?_,?_⟩
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q p hp continuous_fst)
      (h1.mono_left (Ultrafilter.of_le atTop))
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q p hp continuous_snd)
      (h2.mono_left (Ultrafilter.of_le atTop))
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  exact limit_open hp ordered_closed.isOpen_compl
    (.of_forall fun n => (ae_iff.mp (links n).2.2).le)

/-- Each finite law uses its own post-addition observation at k=n+2.
Both limiting projections refer to the same probability measure. -/
theorem finite_actual (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hm : μ.toMeasure ≤ ν.toMeasure) :
    ∃ (q : ℕ → Coupling) (p : Coupling),
      (∀ n, Connects (finite i hg ν n) (finite i hg μ n) (q n)) ∧
      Tendsto q along (𝓝 p) ∧ Connects (marginal hg ν) (marginal hg μ) p := by
  choose q hq using (fun n => finite_ordered (i:=i) hg hm n)
  obtain ⟨p,hp,cp⟩ := joint_limit (finite_tendsto hg ν) (finite_tendsto hg μ) hq
  exact ⟨q,p,hq,hp,cp⟩

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.joint_tight
#print axioms SHEUnified.L14Term.joint_limit
#print axioms SHEUnified.L14Term.finite_actual

import MSGVisitTests

/- Instantiate the ordinary-path bound at the precise tests used in L36.
   The compact multiplicative estimate required by short_ordinary_paths
   is the second conclusion of Laplace order on compact tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples.OrdinaryVisit
open Local16
open Laplace30 Laplace30.Coarse
open VisitPair (Trial Near ShortInput ModifiedInput FirstWindow SecondWindow)
open Laplace30.Coarse.FirstVisit (LaplaceOrder)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w
variable {α γ H : ℝ}
set_option maxHeartbeats 1100000

theorem compact_product {r : Regularization α} {T : ℝ≥0}
    {P : Terminal} (order : LaplaceOrder.{w} α γ) (ht : 0 < T)
    (hs : SchemeTerminal.{w} r γ T P) (L M : ℝ) : SmallProduct P L M := by
  intro g hg cg kg _ _ μ ν _ _ _ _
  apply (order r T ht P hs g L hg ?_ ?_).2 μ ν
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(show IsCompact (tsupport g) from kg).compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from hx)).symm
  · exact finite_empty.subset fun x h => False.elim (h cg.continuousAt)

theorem short_at_visits (ok : RootAux.Admissible α γ) (order : LaplaceOrder.{w} α γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ShortInput.{w} α γ (ManyLog.exponentA α γ) K := by
  obtain ⟨K,hK,h⟩ := short_ordinary_paths.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
  refine ⟨K,hK,?_⟩
  intro s hs f hf δ hδ
  have ht := zero_lt_one.trans_le hs.1
  obtain ⟨g,B,hg,hd,rfl⟩ := short_test hf
  obtain ⟨ξ₀,R,hξ,hR,run⟩ := h s ht {g} B
    (by rintro k (rfl : k = g); exact hg) hd δ hδ
  refine ⟨ξ₀,R,hξ,hR,?_⟩
  intro t near _
  have e := run t.b near.2.1 near.2.2 t.Ω t.P t.F t.d g (mem_singleton g)
    t.μ t.ν t.X t.Y t.v t.v' t.x t.y
  exact e.2 fun _ _ law => compact_product order ht law _ _

end Unified.ManySamples.OrdinaryVisit

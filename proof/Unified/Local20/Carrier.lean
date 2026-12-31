import Unified.Local20.Operator
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A complete space for the weighted Picard iteration. Convergence in
L¹(Ω;L²) yields simultaneous pointwise convergence along a fast sequence
first in Ω and then on the slab. The limit is read predictably. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

theorem ae_summable_error {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ν : Measure Z} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Lp E p ν} {v : Lp E p ν} (h : Summable fun n => ‖u n - v‖) :
    ∀ᵐ z ∂ν, Summable fun n => ‖u n z - v z‖ := by
  have ht : ∑' n, eLpNorm (⇑(u n - v)) p ν ≠ ∞ := by
    simp_rw [← Lp.eNorm_def]
    exact tsum_eNorm_ne_top_iff_summable_norm.mpr h
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ p) ht,
    ae_all_iff.mpr fun n => Lp.coeFn_sub (u n) v] with z hs he
  exact hs.congr fun n => by rw [he n,Pi.sub_apply]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem weighted_of_rep {H : Ω → Field} {S : Ω → Hilbert} (hs : Integrable S P) (hm : ∀ᵐ ω ∂P, Measurable (H ω))
    (he : ∀ᵐ ω ∂P, S ω =ᵐ[slab] weight • H ω) : FiniteWeighted P 2 H := by
  refine ⟨hm,?_,hs.norm.congr ?_⟩
  · filter_upwards [he] with ω h
    rw [← weighted_two_norm h]
    exact eNorm_ne_top
  · filter_upwards [he] with ω h
    simpa only [toReal_eNorm, normAt, wNorm] using congrArg ENNReal.toReal (weighted_two_norm h)

def carrier (P : Measure Ω) (F : Filtration ℝ≥0 m) : Set (Ω →₁[P] Hilbert) :=
  {Y | ∃ X : Ω → Field, Tail.Pred F (readField X) ∧ (∀ᵐ ω ∂P, Measurable (X ω)) ∧
    ∀ᵐ ω ∂P, Y ω =ᵐ[slab] weight • X ω}

theorem carrier_zero (P : Measure Ω) (F : Filtration ℝ≥0 m) : 0 ∈ carrier P F := by
  refine ⟨0, measurable_const, ae_of_all _ fun _ => measurable_const, ?_⟩
  filter_upwards [Lp.coeFn_zero Hilbert 1 P] with ω hw
  rw [hw,Pi.zero_apply,Pi.zero_apply,smul_zero]
  exact Lp.coeFn_zero ℝ 2 slab

theorem carrier_limit {u : ℕ → Ω →₁[P] Hilbert} {v : Ω →₁[P] Hilbert}
    (hu : ∀ n, u n ∈ carrier P F) (h : Summable fun n => ‖u n - v‖) :
    v ∈ carrier P F := by
  unfold carrier at hu
  simp only [mem_ofPred_eq] at hu
  choose X hp hm he using hu
  let L : Ω → Field := fun ω z => limUnder atTop (fun n => X n ω z)
  refine ⟨L, ?_, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h' (n : ℕ) : Measurable (fun q : (ℝ≥0 × Ω) × ℝ =>
        readField (X n) q.1.1 q.1.2 q.2) := hp n
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h' n).stronglyMeasurable)).measurable
  · filter_upwards [ae_all_iff.mpr hm] with ω hw
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (hw n).stronglyMeasurable)).measurable
  · filter_upwards [ae_summable_error h,ae_all_iff.mpr he] with ω hs hw
    filter_upwards [ae_summable_error (u := fun n => u n ω) (v := v ω) hs,
      ae_all_iff.mpr hw,slab_time_ae] with z hz heq ht
    have hl : Tendsto (fun n => u n ω z) atTop (𝓝 (v ω z)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hz.tendsto_atTop_zero
    have h₀ := (weight_pos ht.2 z.2).ne'
    have hx : Tendsto (fun n => X n ω z) atTop (𝓝 (v ω z / weight z)) := by
      refine (hl.div_const _).congr' (Eventually.of_forall fun n => ?_)
      rw [heq n]
      exact mul_div_cancel_left₀ _ h₀
    change v ω z = weight z * limUnder atTop (fun n => X n ω z)
    rw [hx.limUnder_eq,mul_div_cancel₀ _ h₀]

theorem carrier_closed (P : Measure Ω) (F : Filtration ℝ≥0 m) : IsClosed (carrier P F) := by
  apply isClosed_of_closure_subset
  intro v hv
  choose u hu hd using fun n : ℕ => Metric.mem_closure_iff.mp hv ((1/2:ℝ)^n) (by positivity)
  refine carrier_limit hu (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  intro n
  rw [← dist_eq_norm,dist_comm]
  exact (hd n).le

end Unified.Local20

#print axioms Unified.Local20.weighted_of_rep
#check Unified.Local20.carrier_closed
#print axioms Unified.Local20.ae_summable_error
#print axioms Unified.Local20.carrier_zero
#print axioms Unified.Local20.carrier_limit
#print axioms Unified.Local20.carrier_closed

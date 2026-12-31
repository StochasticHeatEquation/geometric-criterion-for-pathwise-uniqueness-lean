import Unified.Local20.Carrier
import Unified.Local20.Comparison
import Mathlib.Topology.MetricSpace.Contracting

/-! Picard in L¹(Ω;L²). The missing version problem is isolated at one
convolution step, without assuming that its input equals its output. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b : Ω → Field} {S : Ω → Hilbert}

theorem carrier_distance {x y : carrier P F} {X Y : Ω → Field}
    (hx : ∀ᵐ ω ∂P, x.val ω =ᵐ[slab] weight • X ω)
    (hy : ∀ᵐ ω ∂P, y.val ω =ᵐ[slab] weight • Y ω) :
    dist x y = (∫ ω, normAt 2 (X - Y) ω ∂P) := by
  change dist x.val y.val = _
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hx,hy,Lp.coeFn_sub x.val y.val] with ω h1 h2 h3
  rw [h3,Pi.sub_apply]
  have he : (x.val ω - y.val ω : Hilbert) =ᵐ[slab] weight • (X-Y) ω := by
    filter_upwards [h1,h2,Lp.coeFn_sub (x.val ω) (y.val ω)] with z h k l
    rw [l,Pi.sub_apply,h,k]
    exact (mul_sub (weight z) (X ω z) (Y ω z)).symm
  simpa only [toReal_eNorm,normAt,wNorm] using congrArg ENNReal.toReal (weighted_two_norm he)

theorem carrier_fixed [IsProbabilityMeasure P] (hs : Integrable S P)
    (K : (Ω → Field) → (ℝ≥0 → Ω → Hilbert) → Prop)
    (step : ∀ X, Tail.Pred F (readField X) → FiniteWeighted P 2 X →
      ∃ M, K X M ∧ Integrable (M 1) P)
    (read : ∀ X, Tail.Pred F (readField X) → FiniteWeighted P 2 X →
      ∀ M, K X M → ∃ V, Tail.Pred F (readField V) ∧
        (∀ᵐ ω ∂P, Measurable (V ω)) ∧ Mild P S M V)
    (half : ∀ X Y, Tail.Pred F (readField X) → Tail.Pred F (readField Y) →
      FiniteWeighted P 2 X → FiniteWeighted P 2 Y →
      ∀ M N, K X M → K Y N → Half P (F 0) (X-Y) (M 1 - N 1)) :
    ∃ X M, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧ K X M ∧ Mild P S M X := by
  have repr (x : carrier P F) : ∃ X, Tail.Pred F (readField X) ∧
      FiniteWeighted P 2 X ∧ ∀ᵐ ω ∂P, x.val ω =ᵐ[slab] weight • X ω := by
    obtain ⟨X,p,hm,he⟩ := x.property
    exact ⟨X,p,weighted_of_rep (L1.integrable_coeFn x.val) hm he,he⟩
  choose X p hx he using repr
  choose M hM hi using fun x => step (X x) (p x) (hx x)
  let Z := fun x => (hs.add (hi x)).toL1 (S + M x 1)
  have hz (x) : Z x =ᵐ[P] (S + M x 1) := (hs.add (hi x)).coeFn_toL1
  have hz' (x) : Z x ∈ carrier P F := by
    obtain ⟨V,q,hm,hu⟩ := read (X x) (p x) (hx x) (M x) (hM x)
    refine ⟨V,q,hm,?_⟩
    filter_upwards [hz x,hu] with ω h k
    rw [h]
    exact k
  let f : carrier P F → carrier P F := fun x => ⟨Z x,hz' x⟩
  have hf : ContractingWith (1/2) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (Z x) (Z y) ≤ _
    rw [dist_eq_norm,L1.norm_eq_integral_norm,carrier_distance (he x) (he y)]
    have ht := (half (X x) (X y) (p x) (p y) (hx x) (hx y) (M x) (M y)
      (hM x) (hM y)).2 univ MeasurableSet.univ
    rw [Measure.restrict_univ] at ht
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) ht
    filter_upwards [Lp.coeFn_sub (Z x) (Z y),hz x,hz y] with ω hd h k
    rw [hd,Pi.sub_apply,h,k,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    rfl
  let : CompleteSpace (carrier P F) := (carrier_closed P F).completeSpace_coe
  let : Nonempty (carrier P F) := ⟨⟨0,carrier_zero P F⟩⟩
  let x := ContractingWith.fixedPoint f hf
  have hfix : Z x = x.val := congrArg Subtype.val (show f x = x from hf.fixedPoint_isFixedPt)
  have hout := hz x
  rw [hfix] at hout
  refine ⟨X x,M x,p x,hx x,hM x,?_⟩
  filter_upwards [hout,he x] with ω h k
  rw [h] at k
  exact k

end Unified.Local20

#check Unified.Local20.carrier_fixed
#print axioms Unified.Local20.carrier_distance
#print axioms Unified.Local20.carrier_fixed

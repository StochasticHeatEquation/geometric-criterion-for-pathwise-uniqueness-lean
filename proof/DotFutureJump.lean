import DotFutureBase
import Unified.Local16.VectorPair

/-! Stable future integrals. Equality of the original PRM restricted to
the future window implies equality of every clipped primitive. The UCP
subsequence is common to the two integrals being compared. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}

def region (r T : ℝ≥0) : Set Point := Prod.fst ⁻¹' Ioc r T

theorem region_meas (r T : ℝ≥0) : MeasurableSet (region r T) :=
  measurable_fst measurableSet_Ioc

theorem clipZero (n : ℕ) : clipMark n 0 = 0 := by
  rw [clipMark,min_eq_right (Nat.cast_nonneg n),max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg n))]

theorem primitive_region {a : Index} {N M : Measure Point} {f : Point → ℝ}
    (h : N.restrict (region r T) = M.restrict (region r T))
    (hs : ∀ z ∉ region r T, f z = 0) (n : ℕ) (s : ℝ≥0) :
    primitive a N f n s = primitive a M f n s := by
  have hz : (region r T).indicator (fun z => clipMark n (f z)) = fun z => clipMark n (f z) := by
    funext z
    by_cases h' : z ∈ region r T
    · exact indicator_of_mem h' _
    rw [indicator_of_notMem h',hs _ h']
    exact (clipZero n).symm
  let V := (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ s}
  have hm : MeasurableSet V := (exhaustion a n).measurable.inter
    (measurableSet_le measurable_fst measurable_const)
  have he (K : Measure Point) :
      (∫ q in V, clipMark n (f q) ∂K) =
      ∫ q in V, clipMark n (f q) ∂K.restrict (region r T) := by
    calc
      _ = ∫ q in V, (region r T).indicator (fun z => clipMark n (f z)) q ∂K := by rw [hz]
      _ = _ := by rw [integral_indicator (region_meas _ _),
        Measure.restrict_restrict (region_meas _ _),Measure.restrict_restrict hm,inter_comm]
  unfold primitive
  rw [he N,h,← he M]

theorem primitive_zero (a : Index) (N : Measure Point) (n : ℕ) (s : ℝ≥0) :
    primitive a N 0 n s = 0 := by
  simp [primitive,clipZero]

variable [IsProbabilityMeasure P] [F.IsComplete P] {a : Index} {D : MarkedPRM a P F}

/-- The noise condition is on the very same random measure D.N. -/
def SameMarks (D : MarkedPRM a P F) (r T : ℝ≥0) (C : Set Ω) (p : Ω → Ω) :=
  ∀ᵐ ω ∂P, ω ∈ C → (D.N ω).restrict (region r T) = (D.N (p ω)).restrict (region r T)

theorem integral_pull (R : Restriction P F r T C p) (noise : SameMarks D r T C p)
    {f g : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D f I) (hj : Compensated D g J)
    (hs : ∀ ω z, z ∉ region r T → f (ω,z) = 0)
    (he : ∀ ω z, g (ω,z) = C.indicator (fun x => f (p x,z)) ω) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, J s ω = C.indicator (I s ∘ p) ω := by
  let X := fun n s ω => primitive a (D.N ω) (fun z => f (ω,z)) n s
  let Y := fun n s ω => primitive a (D.N ω) (fun z => g (ω,z)) n s
  have hx : Local16.Vector.Converges P T X I := by
    intro ε hε
    simpa only [X,Real.norm_eq_abs] using hi.isIntegral T ε hε
  have hy : Local16.Vector.Converges P T Y J := by
    intro ε hε
    simpa only [Y,Real.norm_eq_abs] using hj.isIntegral T ε hε
  obtain ⟨φ,_,lim⟩ := Local16.Vector.pair_limit hx hy
  filter_upwards [lim,R.pull_ae lim,noise] with ω hw hp hn s hst
  have hj' := (hw s hst).2
  by_cases hc : ω ∈ C
  · rw [indicator_of_mem hc,Function.comp_apply]
    have hfg : (fun z => g (ω,z)) = fun z => f (p ω,z) :=
      funext fun z => by rw [he,indicator_of_mem hc]
    refine tendsto_nhds_unique hj' (((hp hc s hst).1).congr' (Eventually.of_forall ?_))
    intro n
    dsimp only [X,Y]
    rw [hfg,primitive_region (hn hc) (hs (p ω))]
  · rw [indicator_of_notMem hc]
    have hg : (fun z => g (ω,z)) = 0 := funext fun z => by simp only [he,indicator_of_notMem hc,Pi.zero_apply]
    refine tendsto_nhds_unique hj' (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
    intro n
    dsimp only [Y]
    rw [hg,primitive_zero]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι] {b : HilbertBasis ι ℝ E} {H : ℝ≥0 → Ω → ℝ → E}

/-- A single event simultaneously for every time up to T. In particular
the coordinatewise exceptional sets do not depend on a sample point. -/
theorem jump_pull (R : Restriction P F r T C p) (noise : SameMarks D r T C p)
    {M L : ℝ≥0 → Ω → E}
    (hM : Jump b D H r T univ M) (hL : Jump b D (pulled r T C p H) r T univ L) :
    ∀ᵐ ω ∂P, ∀ s ≤ T, L s ω = C.indicator (M s ∘ p) ω := by
  have hi (i : ι) : ∀ᵐ ω ∂P, ∀ s ≤ T, ⟪b i,L s ω⟫_ℝ =
      C.indicator ((fun x => ⟪b i,M s x⟫_ℝ) ∘ p) ω := by
    apply integral_pull R noise (hM.2.2 i) (hL.2.2 i)
    · intro ω z hz
      change z ∉ Prod.fst ⁻¹' Ioc r T at hz
      have hx : z ∉ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc r T := fun h => hz h.2
      rw [markedSlice,indicator_of_notMem hx]
    · intro ω z
      by_cases h : z.1 ∈ Ioc r T
      · by_cases hc : ω ∈ C <;> simp [markedSlice,component,pulled,mask,window,h,hc,h.1,h.2]
      · by_cases hc : ω ∈ C <;> simp [markedSlice,h,hc]
  filter_upwards [ae_all_iff.mpr hi] with ω hw s hs
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hw i s hs]
  by_cases hc : ω ∈ C <;> simp [hc]

variable [F.IsRightContinuous]

theorem restricted_future_jump (R : Restriction P F r T C p)
    (noise : SameMarks D r T C p) (b : HilbertBasis ι ℝ E) (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock a.val r T H ω ≠ ∞) :
    Pred F (pulled r T C p H) ∧
    (∀ᵐ ω ∂P, clock a.val r T (pulled r T C p H) ω ≠ ∞) ∧
    ∃ M L, Jump b D H r T univ M ∧ Jump b D (pulled r T C p H) r T univ L ∧
      ∀ᵐ ω ∂P, L T ω = C.indicator (M T ∘ p) ω := by
  have hp := R.pred h
  have hu := R.finite (zero_lt_one.trans a.property.1) hf
  obtain ⟨M,hM⟩ := jump_exists b D h MeasurableSet.univ hf
  obtain ⟨L,hL⟩ := jump_exists b D hp MeasurableSet.univ hu
  exact ⟨hp,hu,M,L,hM,hL,(jump_pull R noise hM hL).mono fun _ hw => hw T le_rfl⟩

end DotIntegrals.Future
end

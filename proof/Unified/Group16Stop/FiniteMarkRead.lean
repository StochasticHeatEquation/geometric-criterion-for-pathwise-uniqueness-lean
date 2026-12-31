import Unified.ConvStable
import Unified.Theory10.VectorSecond
import Unified.Local20.SingleIso
import Unified.Group16Stop.WholeJumpBounds

/-!
Scalar tests of an existing Hilbert jump integral on the whole line.
The only growth input is pathwise L2 and a finite second moment for
the allowed positive marks. No alpha clock or spatial volume bound.
-/
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Group16Stop
open Unified.Stable Unified.Theory10
open Unified.Local20.Single (variance)

variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {a : Stable.Index}
    {T : ℝ≥0} {S : Set Point} {V : Set ℝ}
    {H : ℝ≥0 → Ω → ℝ → E}

/-- Specialize the pathwise estimate to exactly the repository's marked
integral. No spatial restriction is inserted in the norm of H. -/
theorem envelope_localCost (hp : Tail.Pred F H) (hq : Square P T univ H)
    (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    LocalCost a P (markedSlice (fun w s y => ‖H s w y‖) 0 T S) := by
  intro t
  filter_upwards [hq] with ω hw
  have hm : Measurable (vecTest H ω) := (vec_meas hp).comp measurable_prodMk_left
  have : SigmaFinite ((volume : Measure ℝ).comap NNReal.toReal) :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  exact mark_spent_lt_top ((volume : Measure ℝ).comap NNReal.toReal) volume (marks a)
    hv hv2 hs T (vecTest H ω) hm hw t

variable [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure P] [F.IsComplete P]
    [F.IsRightContinuous] {ι : Type*} {d : HilbertBasis ι ℝ E}
    {N : MarkedPRM a P F} {X : ℝ≥0 → Ω → E}

private def tested (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (S : Set Point) (x : E) :=
  markedSlice (fun w s y => ⟪x,H s w y⟫) 0 T S

-- Only the supplied basis identities are used at this stage.
omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem finite_test (j : Tail.Jump d N H 0 T S X) (c : ι → ℝ) (s : Finset ι) :
    Compensated N (tested H T S (∑ i ∈ s, c i • d i))
      (fun t ω => ⟪(∑ i ∈ s, c i • d i),X t ω⟫) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : tested H T S 0 = 0 := by
      funext z
      simp [tested, markedSlice]
    rw [Finset.sum_empty, hz]
    simpa [Pi.zero_def] using Compensated.zero N
  | @insert i s hi ih =>
    let y := ∑ k ∈ s, c k • d k
    have he : tested H T S (c i • d i + y) =
        (fun z => c i * tested H T S (d i) z) + tested H T S y := by
      funext z
      by_cases hz : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T <;>
        simp [tested, markedSlice, hz, inner_add_left, real_inner_smul_left, add_mul, mul_assoc]
    rw [Finset.sum_insert hi, he]
    simp only [inner_add_left, real_inner_smul_left]
    exact ((j.2.2 i).mul (c i)).add ih

/-- The finite-mark analogue of Tail.Jump.scalarize. The test vector may
have unbounded support. No local-cost or all-directions read is assumed. -/
theorem jump_scalarize_square [Countable ι] (j : Tail.Jump d N H 0 T S X)
    (hp : Tail.Pred F H) (hq : Square P T univ H)
    (hS : MeasurableSet S) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hs : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) (x : E) :
    Compensated N (markedSlice (fun w s y => ⟪x,H s w y⟫) 0 T S)
      (fun t ω => ⟪x,X t ω⟫) := by
  classical
  have he := envelope_localCost hp hq hv hv2 hs
  have hm : MarkedPredictable F (tested H T S x) :=
    markedSlice_pred (H := fun w s y => ⟪x,H s w y⟫)
      (hp.comp (f := fun y => ⟪x,y⟫) (by fun_prop)) hS 0 T
  have hc : LocalCost a P (tested H T S x) := by
    intro t
    filter_upwards [he.mul ‖x‖ t] with ω hw
    refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hw
    have hl := ENNReal.ofReal_le_ofReal
      (mark_read_bound S T (vecTest H ω) (le_refl ‖x‖) p)
    simp only [cost, Real.eNorm_eq_ofReal_abs]
    exact min_le_min (pow_le_pow_left₀ zero_le hl 2) hl
  obtain ⟨J,hj,_,_,hjc⟩ := (N.exists_compensated_iff hm).mpr hc
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  let v := fun n : ℕ => ∑ i ∈ w n, (d.repr x) i • d i
  have hlim : Tendsto v atTop (𝓝 x) := (d.hasSum_repr x).comp hw
  have hf (n : ℕ) : Compensated N (tested H T S (v n))
      (fun t ω => ⟪v n,X t ω⟫) :=
    finite_test j (fun i => (d.repr x) i) (w n)
  obtain ⟨B,hB⟩ := hlim.norm.bddAbove_range
  have hpt (z : Ω × Point) :
      Tendsto (fun n => tested H T S (v n) z) atTop (𝓝 (tested H T S x z)) := by
    exact mark_read_tendsto S T (vecTest H z.1) hlim z.2
  have heq (t : ℝ≥0) : J t =ᵐ[P] fun ω => ⟪x,X t ω⟫ := by
    have hi : TendstoInMeasure P (fun n ω => ⟪v n,X t ω⟫) atTop (J t) :=
      Compensated.dominated hf hj (he.mul B)
        (fun n z => mark_read_bound S T (vecTest H z.1)
          (x := v n) (hB (mem_range_self n)) z.2) hpt t
    exact inner_limit_in_measure ((j.1 t).mono (F.le _) le_rfl) hlim hi
  have hpath : ∀ᵐ ω ∂P, ∀ t, J t ω = ⟪x,X t ω⟫ :=
    cadlag_indistinguishable (ae_of_all _ hjc)
      (ae_of_all _ fun ω => (j.2.1 ω).continuous_comp
        (show Continuous (fun y : E => ⟪x,y⟫) by fun_prop)) heq
  exact IsIntegral.compensated (g := tested H T S x) (hj.isIntegral.congr_path hpath) hm hc

end Unified.Group16Stop

#check Unified.Group16Stop.envelope_localCost
#print axioms Unified.Group16Stop.envelope_localCost
#check Unified.Group16Stop.jump_scalarize_square
#print axioms Unified.Group16Stop.jump_scalarize_square

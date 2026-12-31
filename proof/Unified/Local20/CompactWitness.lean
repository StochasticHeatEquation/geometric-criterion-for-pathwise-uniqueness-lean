import Unified.Local20.Construct
import Unified.Local20.Witness
import Unified.Local20.Unweight

/-! Reduce the full weighted comparison to positivity of ordinary
unweighted compact-multiplier equations driven by the original PRM. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι κ : Type*} [Countable ι] [Countable κ]
    {ξ η : Ω → FiniteMeasure ℝ} {b U R : Ω → Field}
    {M : ℝ≥0 → Ω → Hilbert}

def CompactPositive (D : Stable.MarkedPRM a P F) (d : HilbertBasis κ ℝ Conv.Space)
    (b : Ω → Field) (ξ : Ω → FiniteMeasure ℝ) :=
  ∀ n X, Tail.Pred F (readField X) → ∀ Z,
    Tail.Jump d D (rawDriver (linearInput (cut n b) X)) 0 1 univ Z →
      Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z X → Positive P X

theorem jump_positive_of_compact (e : HilbertBasis ι ℝ Hilbert)
    {D : Stable.MarkedPRM a P F} {d : HilbertBasis κ ℝ Conv.Space}
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pos : CompactPositive D d b ξ) :
    ∃ X N, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      Tail.Jump e D (driver (linearInput b X)) 0 1 univ N ∧ Mild P (start ξ) N X ∧ Positive P X := by
  have h := start_meas hξ
  have hi := start_int (hξ.mono (F.le 0) le_rfl) iξ
  have hB := (threshold_pos a.val (stableCost a)).le
  obtain ⟨X,N,p,hx,j,hu⟩ := jump_construct e D h hi hb pb
  choose Y L q hy k hv using fun n => jump_construct e D h hi
    (cut_coeff n hB hb).1 (cut_pred n pb)
  refine ⟨X,N,p,hx,j,hu,(jump_remove_cut hb pb p q hx hy hu hv j k).2 ?_⟩
  intro n
  have hc := cut_coeff n hB hb
  obtain ⟨Z,hZ,hU⟩ := jump_unweighted d hB (Nat.cast_nonneg n) hc.1 hc.2
    (hy n) (cut_pred n pb) (q n) (init_integrable (hξ.mono (F.le 0) le_rfl) iξ)
    (hv n) (k n)
  exact pos n (Y n) (q n) Z hZ hU

theorem jump_witness_of_compact {e : HilbertBasis ι ℝ Hilbert}
    {D : Stable.MarkedPRM a P F} {d : HilbertBasis κ ℝ Conv.Space}
    (hG : G ≤ F 0) (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hη : Measurable[F 0] η) (iη : Integrable (fun ω => ((η ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (pu : Tail.Pred F (readField U)) (iu : FiniteWeighted P 2 U)
    (ir : FiniteWeighted P a.val R) (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (start ξ - start η) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M)
    (posξ : CompactPositive D d b ξ) (posη : CompactPositive D d b η) :
    witness G (F 0) P U (initialField ξ + initialField η)
      (residualClock a.val R) a.val (errorCost (stableCost a)) := by
  obtain ⟨X,N,px,ix,k,hx,hX⟩ := jump_positive_of_compact e hξ iξ hb pb posξ
  obtain ⟨Y,L,py,iy,l,hy,hY⟩ := jump_positive_of_compact e hη iη hb pb posη
  exact jump_witness hG hξ iξ hη iη hb pb pu px py iu ix iy ir pr hu hx hy j k l hX hY

end Unified.Local20

#check Unified.Local20.jump_witness_of_compact
#print axioms Unified.Local20.jump_positive_of_compact
#print axioms Unified.Local20.jump_witness_of_compact

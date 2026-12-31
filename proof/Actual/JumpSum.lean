import Actual.JumpCells
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {v : Paths.Field Ω} {a γ : ℝ} {g : Test} {N K m : ℕ} {c : Node}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {ι : Stable.Index} {D : Stable.MarkedPRM ι P F} {I : ℝ≥0 → Ω → ℝ}
    {w : ℝ → ℝ} {idx : Record} {A : Ω → ArrayR}

/-- Only the recorded rational rectangles are used. Counts of the full
noise and all other coordinates stay in the joint law. -/
def JumpArray (D : MarkedPRM ι P F) (w : ℝ → ℝ) (idx : Record) (A : Ω → ArrayR) :=
  ∀ m c, 2 ≤ c.1 → ∃ I, Compensated D (atom w m c (fun _ => 1)) I ∧
    ∀ T, stop m c ≤ T → ∀ᵐ ω ∂P, I T ω = A ω (idx m c)

theorem comp_sum {ι' : Type*} {s : Finset ι'} {f : ι' → Ω × Point → ℝ}
    {Y : ι' → Ω → ℝ} {T : ℝ≥0}
    (hi : ∀ i ∈ s, ∃ I, Compensated D (f i) I ∧ I T =ᵐ[P] Y i) :
    ∃ I, Compensated D (∑ i ∈ s, f i) I ∧ I T =ᵐ[P] fun ω => ∑ i ∈ s, Y i ω := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,by simpa using Compensated.zero D,by simp;exact EventuallyEq.rfl⟩
  | @insert i s hs ih =>
    obtain ⟨J,hj,hy⟩ := hi i (by simp)
    obtain ⟨K,hk,hz⟩ := ih (fun j h => hi j (Finset.mem_insert_of_mem h))
    refine ⟨J+K,by rw [Finset.sum_insert hs];exact hj.add hk,?_⟩
    filter_upwards [hy,hz] with ω hw hz'
    simp only [Pi.add_apply,hw,hz',Finset.sum_insert hs]

theorem comp_proxy (hA : JumpArray D w idx A) (b : Scheme a)
    (h : Admissible a γ) (hg : Good g) (hv : Paths.PredictableField F.predictable v)
    (N K m : ℕ) :
    ∃ I, Compensated D (lift w (stencil b γ g (slices v) N K m)) I ∧
      I N =ᵐ[P] fun ω => proxy idx b γ g (slices v) N K m (ω,A ω) := by
  let p := part b γ g (slices v) K
  let η := fun c ω => coeff m c (p ω)
  have he : lift w (stencil b γ g (slices v) N K m) =
      ∑ c ∈ grid N K m, atom w m c (η c) := by
    funext z
    simp only [lift,stencil,simple,Finset.sum_mul,Finset.sum_apply,atom,η,p]
  rw [he]
  refine comp_sum (Y:=fun c ω => η c ω * A ω (idx m c)) (T:=N) ?_
  intro c hc
  obtain ⟨J,hj,hj'⟩ := hA m c (fits hc).1
  obtain ⟨M,hM⟩ := hg.2
  have hb (ω) : ‖η c ω‖ ≤ M * (K:ℝ)^γ :=
    past_bound (clipped (read:=slices v) b h.pos h.sub.le hM K ω) _ _
  refine ⟨_,pull_cell (fits hc).1 hb (past_meas hv b γ hg K (fits hc).1 m) hj,?_⟩
  filter_upwards [hj' _ (stop_le hc)] with ω hw
  exact congrArg (η c ω * ·) hw

end SHEClosed.Actual.Limit

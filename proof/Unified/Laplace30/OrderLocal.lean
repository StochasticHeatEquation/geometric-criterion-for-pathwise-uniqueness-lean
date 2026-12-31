import Unified.Laplace30.OrderPairs
import RateIdentification

/-! Match the precise L22 ForwardLocal formulas to the physical fields.
The exterior zero in the marked model is compared only inside the sum. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (sites SiteEquation zeroOutside)
open Theory12.DC30 (activeSites Tests)
open Theory13.DC30 (ForwardLocal white_dynkin_of_local marked_dynkin_of_local)
open Unified.Laplace30.DualOrder.Lattice (Profile cone)
set_option maxHeartbeats 370000

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {b : Fixed 2} {T : ℝ≥0} {Y : GridFamily Ω}
    {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    {B : Fixed δ.val} {a : Admissible δ.val γ}

def WhiteLocal (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (k : ℕ) (μ : State) (Z J : SiteField Ω (k+2)), SiteEquation W μ T b.ξ γ Z J →
    ∀ w ∈ cone (domain k), Nonempty (ForwardLocal P F (domain k) (mesh k) b.ξ γ 2
      (fun _ => 1) w T (Theory13.DC30.cells Z))

def MarkedLocal (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) (T : ℝ≥0) : Prop :=
  ∀ k x, x ∈ cone (domain k) → ∀ Z : Ω → Theory11.Path (domain k),
    Theory11.Forever (jumpModel B a k) N (fun _ => 0) (fun _ => vector k x) Z →
    ∀ w ∈ cone (domain k), Nonempty (ForwardLocal P F (domain k) (mesh k) B.ξ γ δ.val
      (zeroOutside (domain k) (activeSites (k+2) B.A)) w T
      (Theory13.DC30.cells (fun t ω => Z ω t)))

theorem WhiteLocal.dynkin (h : WhiteLocal W b γ T) (a : Admissible 2 γ) (ht : 0 < T)
    (k : ℕ) : WhiteDynkin W (k+2) b.ξ γ T := by
  intro μ Z J hZ w hw s t hs hst ht'
  obtain ⟨r⟩ := h k μ Z J hZ w hw
  exact white_dynkin_of_local (Nat.succ_pos (k+1)) (NNReal.coe_pos.mpr ht) b.pos
    a.power a.sub hZ hw r hs hst ht'

theorem MarkedLocal.dynkin (h : MarkedLocal N B a T) : MarkedDynkin N B a T := by
  intro k x hx Z hz X w hw s t hs hst ht
  obtain ⟨r⟩ := h k x hx Z hz w hw
  have hg := (div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power
  have hc : Theory13.action (domain k) (mesh k) δ.val (activity B.A k) =
      Theory13.action (domain k) (mesh k) δ.val
        (zeroOutside (domain k) (activeSites (k+2) B.A)) := by
    funext C z y
    unfold Theory13.action
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [zeroOutside,dite_eq_left hi]
    exact congrArg (fun t => t * y i ^ δ.val * C (z i)) (jump_active B a k ⟨i,hi⟩).symm
  rw [hc]
  exact marked_dynkin_of_local (Nat.succ_pos (k+1)) B.pos hg a.sub
    (fun i => hx i.val i.property) hz hw r hs hst ht

end Unified.Laplace30.DualOrder

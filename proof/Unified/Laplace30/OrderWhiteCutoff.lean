import L38WhiteLocal
import Unified.Laplace30.OrderActualCutoff

/-! Physical Gaussian systems on every n=k+2. The local rate is
independent of the extension of the activity outside the killed grid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Theory14.Dual (Model)
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory13.DC30 (ForwardLocal logRate)
open Unified.Laplace30.DualOrder.Lattice (Profile cone CutoffConclusion LocalForward
  finiteValue terminalLaw)
set_option maxHeartbeats 430000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {b : Fixed 2} {Y : GridFamily Ω} {T : ℝ≥0}

theorem AllWhite.actual_evolution (h : AllWhite W b γ Y) (a : Admissible 2 γ)
    (ht : 0 < T) : GridEvolution P b γ T Y :=
  (h.at T).evolution a ht (white_dynkin_actual W b a ht)

theorem AllWhite.local_forward (h : AllWhite W b γ Y) (a : Admissible 2 γ)
    (k : ℕ) (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k) (hd : L.α = 2)
    (he : ∀ i ∈ domain k, L.e i = activity b.A k i) :
    LocalForward P F L b.ξ γ T (Y k) := by
  have E := h.actual_evolution a ht k
  refine ⟨E.law,E.initial,?_,?_⟩
  · rw [hl,hd]
    exact E.moment
  · intro x hx w hw
    obtain ⟨ρ,Z,J,_,hz,eq⟩ := h k x hx
    rw [eq,hl,hd]
    have e : logRate (domain k) (mesh k) 2 L.e =
        logRate (domain k) (mesh k) 2 (fun _ => 1) := by
      funext C u v
      unfold logRate
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i hi]
      simp [activity,b.full rfl]
    unfold ForwardLocal
    rw [e]
    exact white_local W b a T k ρ Z J (hz _ T.coe_nonneg) w hw

theorem AllWhite.cutoff (h : AllWhite W b γ Y) (a : Admissible 2 γ)
    (k : ℕ) (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k) (hd : L.α = 2)
    (he : ∀ i ∈ domain k, L.e i = activity b.A k i)
    (hr : Represents L.κ b.ξ L.α γ) : CutoffConclusion P L b.ξ γ T (Y k) :=
  (h.local_forward a k ht L hl hd he).cutoff hd.le b.pos
    (hd.symm ▸ a.power) a.sub ht hr

theorem white_lattice_dual_actual (W : WhiteNoise P F) (b : Fixed 2)
    (a : Admissible 2 γ) :
    ∃ Y, AllWhite W b γ Y ∧ ∀ (T : ℝ≥0), 0 < T → ∀ k : ℕ,
      (∀ (L : Model (domain k)), L.l = mesh k → L.α = 2 →
        (∀ i ∈ domain k, L.e i = activity b.A k i) →
        Represents L.κ b.ξ L.α γ → CutoffConclusion P L b.ξ γ T (Y k)) ∧
      (∀ f : Lattice.Vector (domain k), 0 ≤ f →
        let H := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
        ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
          ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y)) := by
  obtain ⟨Y,hY⟩ := all_white_exists W b a
  exact ⟨Y,hY,fun T ht k => ⟨hY.cutoff a k ht,(hY.actual_evolution a ht).finite a ht k⟩⟩

end Unified.Laplace30.DualOrder

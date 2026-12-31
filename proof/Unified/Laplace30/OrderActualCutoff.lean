import ActualSites14
import Unified.Laplace30.OrderUnique
import Unified.Laplace30.OrderV12

/-! All positive cutoffs of each representing measure on a single
actual marked family. Its law is the unique physical law by
MarkedGrids.law. The family is chosen before T, κ, ε, f and x. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Theory14.Dual (Model)
open SHEUnified.R3
open scoped NNReal ENNReal
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Theory12 (sites)
open Theory12.DC30 (markedModel activeSites)
set_option maxHeartbeats 580000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {δ : Stable.Index} {γ : ℝ} {N : Stable.MarkedPRM δ P F} {B : Fixed δ.val}
    {a : Admissible δ.val γ} {Y : GridFamily Ω}

namespace Lattice

def CutoffConclusion (P : Measure Ω) {D : Finset ℤ} (L : Model D)
    (ξ γ : ℝ) (T : ℝ≥0) (X : Profile → ℝ → Ω → Profile) : Prop :=
  ∀ f : Start D, Comparison P L ξ γ T X f ∧
    (∀ (V W : Family L), Strong L V W → ∀ x ∈ cone D,
      (∫ η, Theory13.laplace D L.l x (V f (T,η)) ∂Q L) ≤ forward P D L.l T X f.val x) ∧
    (∀ (V W : Family L), Strong L V W → ∀ x ∈ cone D,
      let R := ∫ t in (0:ℝ)..(T:ℝ), ∫ z, meshRemainder L ξ γ (X x t z.1)
        (dualPath L f V ((T:ℝ)-t) z.2) ∂P.prod (Q L)
      forward P D L.l T X f.val x - dualValue L T f V x = R ∧ 0 ≤ R)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem LocalForward.cutoff {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {ξ : ℝ}
    {X : Profile → ℝ → Ω → Profile}
    (h : LocalForward P F L ξ γ T X)
    (hu : L.α ≤ 2) (hξ : 0 < ξ) (hg : 1/L.α ≤ γ)
    (hs : γ < 1) (ht : 0 < T) (hr : Represents L.κ ξ L.α γ) :
    CutoffConclusion P L ξ γ T X := by
  intro f
  obtain ⟨cmp,sgn⟩ := compare_from_local_forward hu hξ hg hs ht hr h f
  exact ⟨cmp,sgn,defect_from_local_forward hu hξ hg hs ht hr h f⟩

end Lattice
open Unified.Laplace30.DualOrder.Lattice (Profile cone CutoffConclusion finiteValue terminalLaw)

theorem marked_cutoff_exists (N : Stable.MarkedPRM δ P F) {n : ℕ} (hn : 0 < n)
    (A : Set ℝ) {ξ : ℝ} (hξ : 0 < ξ) (a : Admissible δ.val γ) :
    ∃ X : Profile → ℝ → Ω → Profile,
      (∀ x ∈ cone (sites n), ∃ Z : Ω → Theory11.Path (sites n),
        Theory11.Forever (markedModel A hn hξ
          ((div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power) a.sub.le)
          N (fun _ => 0) (fun _ => fun i => x i.val) Z ∧
        X x = Theory13.DC30.cells (fun t ω => Z ω t)) ∧
      ∀ (T : ℝ≥0), 0 < T → ∀ (L : Model (sites n)), L.l = 1/n → L.α = δ.val →
        (∀ i : sites n, L.e i.val = activeSites n A i) →
        Represents L.κ ξ L.α γ → CutoffConclusion P L ξ γ T X := by
  have hg := (div_nonneg zero_le_one (zero_lt_one.trans a.lower).le).trans a.power
  obtain ⟨X,hX,hf⟩ := marked_local_forward_exists N hn A hξ hg a.sub
  refine ⟨X,hX,?_⟩
  intro T ht L hl ha he hr
  exact (hf T L hl ha he).cutoff (ha.trans_le a.upper) hξ (ha.symm ▸ a.power) a.sub ht hr

theorem MarkedGrids.cutoff (h : MarkedGrids N B a Y)
    (k : ℕ) (T : ℝ≥0) (ht : 0 < T) (L : Model (domain k)) (hl : L.l = mesh k)
    (hd : L.α = δ.val) (he : ∀ i ∈ domain k, L.e i = activity B.A k i)
    (hr : Represents L.κ B.ξ L.α γ) : CutoffConclusion P L B.ξ γ T (Y k) :=
  (h.local_forward k T L hl hd he).cutoff (hd.trans_le a.upper) B.pos
    (hd.symm ▸ a.power) a.sub ht hr

theorem marked_lattice_dual_actual (N : Stable.MarkedPRM δ P F) (B : Fixed δ.val)
    (a : Admissible δ.val γ) :
    ∃ Y, MarkedGrids N B a Y ∧ ∀ (T : ℝ≥0), 0 < T → ∀ k : ℕ,
      (∀ (L : Model (domain k)), L.l = mesh k → L.α = δ.val →
        (∀ i ∈ domain k, L.e i = activity B.A k i) →
        Represents L.κ B.ξ L.α γ → CutoffConclusion P L B.ξ γ T (Y k)) ∧
      (∀ f : Lattice.Vector (domain k), 0 ≤ f →
        let H := finiteValue (terminalLaw P (domain k) T (Y k)) (mesh k) f
        ConvexOn ℝ (Ici (0 : Lattice.Vector (domain k))) H ∧
          ∀ x y : Lattice.Vector (domain k), 0 ≤ x → 0 ≤ y → H x * H y ≤ H (x+y)) := by
  obtain ⟨Y,hY⟩ := marked_grids_exist N B a
  exact ⟨Y,hY,fun T ht k => ⟨hY.cutoff k T ht,(hY.actual_evolution T).finite a ht k⟩⟩

end Unified.Laplace30.DualOrder

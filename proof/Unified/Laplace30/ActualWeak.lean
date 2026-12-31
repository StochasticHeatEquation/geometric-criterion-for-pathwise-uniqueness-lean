import Unified.Laplace30.WhitePass
import Unified.Laplace30.WeakGridLaw
import Unified.Laplace30.SeparatedProduct
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

def Regularization.asFixed (r : Regularization α) : Strong.Fixed α :=
  ⟨r.ξ,r.positive,r.D,r.interval,r.bounded,r.full⟩

theorem SchemeTerminal.law_eq_actual (hs : SchemeTerminal.{u} (ofFixed B) γ T K)
    (ok : RootAux.Admissible α γ) (h : DualOrder.Physical d B γ U) :
    K = DualOrder.laws P U T := by
  funext μ
  obtain ⟨v,hv⟩ := h μ
  exact hs.map_B106 ok (D:=d) (X:=U μ) (a:=v) hv

theorem SchemeTerminal.weak_actual (hs : SchemeTerminal.{u} (ofFixed B) γ T K)
    (ok : RootAux.Admissible α γ) (h : DualOrder.Physical d B γ U)
    (p : DualOrder.GridPass P U T Y)
    (mY : ∀ k, ∀ x ∈ DualOrder.Lattice.cone (DualOrder.domain k), Measurable (Y k x T)) :
    Mesh.WeakPass K (Mesh.realized P Y T) := by
  rw [hs.law_eq_actual ok h]
  exact Mesh.weak_from_probes p (fun μ => (h.adapted μ T).mono (F.le _) le_rfl) mY

variable {W : WhiteNoise P F} {b : Strong.Fixed 2}

theorem WhiteGrid.scheme_weak (hs : SchemeTerminal.{u} (ofFixed b) γ T K)
    (ok : RootAux.Admissible 2 γ) (ht : 0 < T)
    (hw : DualOrder.WhiteGrids W b γ T Y) :
    Mesh.WeakPass K (Mesh.realized P Y T) := by
  obtain ⟨U,u⟩ := DualOrder.physical_exists (.white W) b ok
  exact hs.weak_actual ok u (actual_pass ht ok hw u) (fun k x hx =>
    (grid_positive ht ok hw k x hx).obs T ⟨T.coe_nonneg,le_rfl⟩)

/-- The Gaussian weak passage for every SchemeTerminal is unconditional.
No finite Dynkin identities are used. -/
theorem white_weak_exists (ok : RootAux.Admissible 2 γ) (ht : 0 < T)
    {r : Regularization 2} (hs : SchemeTerminal.{u} r γ T K) :
    ∃ R, Mesh.WeakPass K R := by
  obtain ⟨Λ,n,Q,ip,G,iG,jG,D,_,_,_,_⟩ := hs 0
  let _ := n
  let _ := ip
  let _ := iG
  let _ := jG
  obtain ⟨W,_⟩ := white_index D rfl
  obtain ⟨Z,hZ⟩ := DualOrder.white_grids_exist W r.asFixed γ ok T
  exact ⟨Mesh.realized Q Z T,WhiteGrid.scheme_weak (b:=r.asFixed) hs ok ht hZ⟩

end Unified.Laplace30

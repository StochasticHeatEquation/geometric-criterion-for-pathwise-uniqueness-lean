import Old104ConcreteBasis
import Unified.Joint104.BasisCharge
noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Local19
set_option maxRecDepth 2048
set_option maxHeartbeats 250000
set_option exponentiation.threshold 512
open Joint104.Control Joint104.Literal.ControlPack

theorem combine_caps (xs : List Joint104.Control.Size) (v : Joint104.Control.Size)
    (h : v ∈ xs) : v.e ≤ (combineSizes xs).e ∧ v.m ≤ (combineSizes xs).m := by
  constructor
  · exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨v,h,rfl⟩)
  · exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨v,h,rfl⟩)

theorem old_basis_global_caps_raw (p : ℕ) (hp : p < 55) :
    (measure (basisPanel p (Joint104.Literal.Cardinal.nodes 22))).e ≤ globalSize.e ∧
    (measure (basisPanel p (Joint104.Literal.Cardinal.nodes 22))).m ≤ globalSize.m := by
  have heq := congrArg (fun l : List Joint104.Control.Size => l[p]?) measured
  have hr : p < (List.range 55).length := by simpa
  rw [List.getElem?_map,List.getElem?_eq_getElem hr,Option.map_some,List.getElem_range] at heq
  have hplen : panelSizes.length=55 := by
    have h := congrArg List.length measured
    simpa only [List.length_map,List.length_range] using h.symm
  have hp' : p < panelSizes.length := by rw [hplen]; exact hp
  rw [List.getElem?_eq_getElem hp',Option.some.injEq] at heq
  have h := combine_caps panelSizes panelSizes[p] (List.getElem_mem hp')
  have hcap : combineSizes panelSizes = globalSize := by
    rw [← measured]
    exact sharedSize
  rw [hcap] at h
  rw [heq]
  exact h
theorem old_basis_global_caps (p : Fin 55) :
    Joint104.Literal.Cardinal.width (oldBasisMatrix p) ≤ globalSize.e ∧
    Joint104.Literal.Cardinal.magnitude (oldBasisMatrix p) ≤ globalSize.m := by
  simpa only [Joint104.Control.measure,oldBasisMatrix] using old_basis_global_caps_raw p.val p.isLt
theorem old_basis_center (start : ℕ) (raw : List ℕ)
    (h : sourceBasis start raw) (r : Fin 5) (k : Fin 22) (i : Fin 20)
    (hp : start+r.val < 55) :
    ((readRow (22*r.val+k.val) raw)[i.val]?).getD 0 =
      (Joint104.Literal.Cardinal.atI ((oldBasisMatrix ⟨start+r.val,hp⟩)[k.val]?.getD []) i.val).lo := by
  let p : Fin 55 := ⟨start+r.val,hp⟩
  have hk : k.val < (oldBasisMatrix p).length := by rw [old_basis_matrix_len]; exact k.isLt
  have hi : i.val < ((oldBasisMatrix p)[k.val]?.getD []).length := by rw [old_basis_matrix_row_len]; exact i.isLt
  rw [h.2.2 r.val r.isLt k.val k.isLt]
  change ((((oldBasisMatrix p).map (fun row => row.map Joint104.Literal.Fixed.I.lo))[k.val]?.getD [])[i.val]?).getD 0 = _
  rw [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,List.getElem?_map]
  unfold Joint104.Literal.Cardinal.atI
  rw [List.getElem?_eq_getElem hk,Option.getD_some] at hi
  rw [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  simp only [Option.getD_some,List.getElem?_eq_getElem hi]

theorem old_basis_cell_local (p : Fin 55) (k : Fin 22) (i : Fin 20) :
    let v := Joint104.Literal.Cardinal.atI ((oldBasisMatrix p)[k.val]?.getD []) i.val
    CertDot.Holds ⟨v.lo,Joint104.Literal.Cardinal.width (oldBasisMatrix p)⟩ (CertBatch.b19 (p,k) i) ∧
      v.lo.natAbs ≤ Joint104.Literal.Cardinal.magnitude (oldBasisMatrix p) := by
  let row := (oldBasisMatrix p)[k.val]?.getD []
  let v := Joint104.Literal.Cardinal.atI row i.val
  have hk : k.val < (oldBasisMatrix p).length := by rw [old_basis_matrix_len]; exact k.isLt
  have hi : i.val < row.length := by unfold row; rw [old_basis_matrix_row_len]; exact i.isLt
  have hr : row ∈ oldBasisMatrix p := by
    unfold row
    rw [List.getElem?_eq_getElem hk,Option.getD_some]
    exact List.getElem_mem hk
  have hv : v ∈ row := by
    unfold v Joint104.Literal.Cardinal.atI
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  exact old_cell (xs:=oldBasisMatrix p) (row:=row) (a:=v) hr hv (old_basisPanel_mem p k i)

#print axioms old_basis_global_caps
#print axioms old_basis_center
#print axioms old_basis_cell_local
end Old104Adapter

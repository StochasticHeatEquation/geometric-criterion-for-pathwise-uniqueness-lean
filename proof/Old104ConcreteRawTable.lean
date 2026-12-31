import Old104ConcreteDot
import Old104ConcreteInterpMatrix
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack CertBatch Unified.Local19 SHEUnified.R1
open Finset
set_option maxRecDepth 2048
set_option maxHeartbeats 350000
set_option exponentiation.threshold 512

/-- Literal original table decoder at unchanged 55×22×13×19×20 address. -/
def oldTable : TableArray ℤ := fun p k i j c =>
  Table.atIndex (Table.panels[p.val]?.getD [])
    (k.val*4940+(i.val*19+j.val)*20+c.val)

theorem old_raw_len (p k c : ℕ) :
    (Width.rawColumn (Table.panels[p]?.getD []) k c).length=247 := by
  rw [Width.rawColumn_eq]
  simp

theorem old_raw_at (p : Fin 55) (k : Fin 22) (c : Fin 20) (x : Fin 13) (y : Fin 19) :
    ((Width.rawColumn (Table.panels[p.val]?.getD []) k.val c.val)[x.val*19+y.val]?).getD 0 =
      oldTable p k x y c * (2:ℤ)^174 := by
  rw [Width.rawColumn_eq]
  have h : x.val*19+y.val < (List.range 247).length := by simp; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,List.getElem_range]
  rfl

theorem table_exact_cell (z : ℤ) :
    CertDot.Holds ⟨z*(2:ℤ)^174,0⟩ ((z:ℝ)/2^50) := by
  unfold CertDot.Holds CertDot.S
  simp only [Int.cast_mul,Int.cast_zero]
  have he : (2:ℝ)^224=(2:ℝ)^174*(2:ℝ)^50 := by rw [←pow_add]
  rw [he,mul_assoc,mul_comm ((2:ℝ)^50),div_mul_cancel₀ _ (by positivity)]
  rw [mul_comm]
  simp only [Int.cast_pow,Int.cast_ofNat,sub_self,abs_zero,le_refl]

theorem old_raw_operand (start : ℕ) {raw : List (List ℕ)}
    (h : Input start raw) (r : Fin 5) (k : Fin 22) (c : Fin 20)
    (x : Fin 13) (y : Fin 19) (hp : start+r.val < 55) :
    let z := ((Width.rawColumn (Table.panels[start+r.val]?.getD []) k.val c.val)[x.val*19+y.val]?).getD 0
    CertDot.Holds ⟨z,0⟩ (tableVal oldTable (⟨start+r.val,hp⟩,k) c x y) ∧
    |z| ≤ (maximum raw:ℤ) := by
  let p : Fin 55 := ⟨start+r.val,hp⟩
  have he := old_raw_at p k c x y
  have hc : c.val < raw.length := by rw [(extent h).1]; exact c.isLt
  have hraw := fromRaw h r.isLt k.isLt hc
  have hx : x.val*19+y.val < (Width.rawColumn (Table.panels[start+r.val]?.getD []) k.val c.val).length := by
    rw [old_raw_len]; omega
  have hx' : x.val*19+y.val < (readRow (22*r.val+k.val) raw[c.val]).length := by rw [hraw]; exact hx
  have hm := (maxBound (xs:=raw) (m:=maximum raw)).mp le_rfl
    _ (List.getElem_mem hc) (22*r.val+k.val) (by omega)
    ((readRow (22*r.val+k.val) raw[c.val])[x.val*19+y.val]) (List.getElem_mem hx')
  have hm' : (((readRow (22*r.val+k.val) raw[c.val])[x.val*19+y.val]?).getD 0).natAbs ≤ maximum raw := by
    rw [List.getElem?_eq_getElem hx',Option.getD_some]
    exact hm
  rw [hraw] at hm'
  dsimp only
  refine ⟨?_,?_⟩
  · rw [he]
    exact table_exact_cell (oldTable p k x y c)
  · rw [←Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hm'

#print axioms old_raw_at
#print axioms table_exact_cell
#print axioms old_raw_operand
end Old104Adapter
import Old104ConcreteKronecker
noncomputable section
namespace Old104Adapter
open Joint104.Literal.Cardinal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxRecDepth 2048
set_option maxHeartbeats 300000

/-- Shared old Cardinal.reference caps are taken over the literal product
    matrix rows, not a replacement bound. -/
theorem old_matrix_cell (mat : List (List OldI)) (row : List OldI) (v : OldI)
    {x : ℝ} (hr : row ∈ mat) (hv : v ∈ row) (hx : inside (toI v) x) :
    CertDot.Holds ⟨v.lo,(mat.map (fun r => width [r])).foldl max 0⟩ x ∧
    |v.lo| ≤ (((mat.map (fun r => magnitude [r])).foldl max 0 : ℕ):ℤ) := by
  have hm : (magnitude [row]) ≤ (mat.map (fun r => magnitude [r])).foldl max 0 := by
    exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨row,hr,rfl⟩)
  have he : (width [row]) ≤ (mat.map (fun r => width [r])).foldl max 0 := by
    exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨row,hr,rfl⟩)
  have hc := old_cell (xs:=[row]) (row:=row) (a:=v) (x:=x) (by simp) hv hx
  refine ⟨?_,?_⟩
  · exact CertDot.widen (a:=CertDot.start (toI v) (width [row])) hc.1 he
  · rw [←Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hc.2.trans hm)

theorem old_reference_cell (a b : List (List OldI)) {i j k l : ℕ}
    (hi : i < a.length) (hj : j < b.length) (hk : k < a.length) (hl : l < b.length)
    {X Y : ℝ}
    (hA : inside (toI (atI (a[k]?.getD []) i)) X)
    (hB : inside (toI (atI (b[l]?.getD []) j)) Y) :
    CertDot.Holds ⟨(((reference a b).low[i*b.length+j]?.getD [])[k*b.length+l]?).getD 0,
      (reference a b).e⟩ (X*Y) ∧
    |(((reference a b).low[i*b.length+j]?.getD [])[k*b.length+l]?).getD 0| ≤ (reference a b).ma := by
  let mat := product a b
  let row := mat[i*b.length+j]?.getD []
  let v := atI row (k*b.length+l)
  have hr : row ∈ mat := product_row_mem a b hi hj
  have hv : v ∈ row := product_cell_mem a b hi hj hk hl
  have hmem : inside (toI v) (X*Y) := by
    unfold v row mat
    rw [product_at a b hi hj hk hl,mul_eq]
    exact mul_mem hA hB
  rw [ref_low a b hi hj hk hl]
  exact old_matrix_cell mat row v hr hv hmem

#print axioms old_matrix_cell
#print axioms old_reference_cell
/-- Actual historic PositiveSource's parameter operand (same source data,
    same nx/nb orders) has real cardinal conversion coefficients and exactly
    the original shared radii and magnitudes. -/
theorem old_parameter_weight {b : Joint104.Literal.Box} {r : Joint104.Literal.Local.Input}
    {row : Joint104.Bernstein.Row} {d : Joint104.Control.Data}
    (hs : Joint104.Control.Source r row b d)
    (hx : b.nx ∈ Joint104.Literal.Cardinal.orders)
    (hy : b.nb ∈ Joint104.Literal.Cardinal.orders)
    (a i : Fin b.nx × Fin b.nb) :
    CertDot.Holds ⟨((d.param.low[a.1.val*b.nb+a.2.val]?.getD [])[i.1.val*b.nb+i.2.val]?).getD 0,
      d.param.e⟩
      (CertConversion.column (fun j : Fin b.nx => (1-Real.cos (Unified.Local19.angle b.nx j))/2) i.1 a.1.val *
       CertConversion.column (fun j : Fin b.nb => (1-Real.cos (Unified.Local19.angle b.nb j))/2) i.2 a.2.val) ∧
    |((d.param.low[a.1.val*b.nb+a.2.val]?.getD [])[i.1.val*b.nb+i.2.val]?).getD 0| ≤ d.param.ma := by
  rw [Joint104.Control.parameterComputed hs]
  unfold expected
  have ha := old_computed_mem (old_allowed_grid hx) i.1 a.1
  have hb := old_computed_mem (old_allowed_grid hy) i.2 a.2
  have h := old_reference_cell (computed (nodes b.nx)) (computed (nodes b.nb))
    (i:=a.1.val) (j:=a.2.val) (k:=i.1.val) (l:=i.2.val)
    (by rw [computed_len]; exact a.1.isLt) (by rw [computed_len]; exact a.2.isLt)
    (by rw [computed_len]; exact i.1.isLt) (by rw [computed_len]; exact i.2.isLt) ha hb
  simpa only [computed_len] using h

#print axioms old_parameter_weight
end Old104Adapter
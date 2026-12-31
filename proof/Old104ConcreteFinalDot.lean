import Old104ConcreteDot
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Control Old104Semantic CertDot
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option exponentiation.threshold 512

/-- Actual old ScalarPanel final amplitudeDot, retaining the same packed
    amplitude vector, exact field inputs and shared config radii/caps. -/
theorem old_final_dot {d : Data} {n start i j : ℕ} {w : List ℤ}
    {ys : List ℕ} {cfg : Nonzero.Config} {x y : Fin 22 → ℝ}
    (ha : ∀ k, Holds ⟨((ys[k.val]?.getD 0:ℕ):ℤ)-2^244,cfg.e⟩ (x k))
    (hb : ∀ k, Holds
      ⟨Width.quantized (ControlPack.inputFor d n start i k.val j) w,cfg.f⟩ (y k))
    (hc : ∀ k : Fin 22, |((ys[k.val]?.getD 0:ℕ):ℤ)-2^244| ≤ cfg.ma)
    (hd : ∀ k : Fin 22, |Width.quantized (ControlPack.inputFor d n start i k.val j) w| ≤ cfg.mb) :
    Holds ⟨amplitudeDot d n start i j w ys / Fixed.S,Nonzero.allowance cfg⟩
      (∑ k, x k*y k) := by
  let a : Fin 22 → Cell := fun k => ⟨((ys[k.val]?.getD 0:ℕ):ℤ)-2^244,cfg.e⟩
  let b : Fin 22 → Cell := fun k => ⟨Width.quantized (ControlPack.inputFor d n start i k.val j) w,cfg.f⟩
  have h := old_dot_enclosed (a:=a) (b:=b) ha hb hc hd (fun _=>le_rfl) (fun _=>le_rfl)
  have he : center a b = amplitudeDot d n start i j w ys := by
    unfold center amplitudeDot
    have e : (List.range 22).map (fun h => (((ys[h]?.getD 0:ℕ):ℤ)-2^244) * (Width.quantized (ControlPack.inputFor d n start i h j) w)) =
        List.ofFn (fun k : Fin 22 => (a k).center*(b k).center) := by
      apply List.ext_getElem
      · simp
      intro k h₀ h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, a, b]
    rw [e,List.sum_ofFn]
  rw [he] at h
  change Holds ⟨amplitudeDot d n start i j w ys / Old104Semantic.F,1 + Old104Semantic.up (cost 22 cfg.ma cfg.mb cfg.e cfg.f) Old104Semantic.F⟩ (∑ k, x k*y k) at h
  simpa only [Nonzero.allowance,Old104Semantic.F,Old104Semantic.up,Fixed.S,Unified.Theory07.Grid.Fixed.S,
    Fixed.up,Unified.Theory07.Grid.Fixed.up,cost,mul_comm cfg.ma cfg.f, Nat.cast_ofNat] using h

/-- Direct rootpoint comparison for actual old ScalarPanel.finish.
    Guard equality is a separate exact old Local.valid/geometry lemma. -/
theorem old_final_point {d : Data} {n start i j : ℕ} {w : List ℤ}
    {ys : List ℕ} {cfg : Nonzero.Config} {r : Local.Input}
    {X Y : Unified.Local19.Panel} {M : ℝ} {x y : Fin 22 → ℝ}
    (ha : ∀ k, Holds ⟨((ys[k.val]?.getD 0:ℕ):ℤ)-2^244,cfg.e⟩ (x k))
    (hb : ∀ k, Holds
      ⟨Width.quantized (ControlPack.inputFor d n start i k.val j) w,cfg.f⟩ (y k))
    (hc : ∀ k : Fin 22, |((ys[k.val]?.getD 0:ℕ):ℤ)-2^244| ≤ cfg.ma)
    (hd : ∀ k : Fin 22, |Width.quantized (ControlPack.inputFor d n start i k.val j) w| ≤ cfg.mb)
    (hAdj : CertTree.adj X Y M = (r.charge:ℤ)-r.deduction) :
    ⌈2^38*(∑ k,x k*y k)⌉ + CertTree.adj X Y M + (if j=0 then 1024 else 0) ≤
      Nonzero.finish cfg r j (amplitudeDot d n start i j w ys) := by
  have h := old_final_dot ha hb hc hd
  have t := old_finish_upper (X:=X) (Y:=Y) (M:=M) (V:=0)
    (j:=j) (z:=amplitudeDot d n start i j w ys) (rad:=Nonzero.allowance cfg)
    (charge:=r.charge) (deduction:=r.deduction) (extra:=0) h hAdj (by simp)
  simpa only [mul_zero,Int.ceil_zero,add_zero,Nonzero.finish,Old104Semantic.F,
    Old104Semantic.up,Old104Semantic.divUnit,Fixed.S,Unified.Theory07.Grid.Fixed.S,Fixed.up,Unified.Theory07.Grid.Fixed.up] using t

#print axioms old_final_dot
#print axioms old_final_point
end Old104Adapter
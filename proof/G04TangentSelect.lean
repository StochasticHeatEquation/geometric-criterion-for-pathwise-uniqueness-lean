import G04TangentSlope

noncomputable section
namespace L18Link19.Direct.TangentProof
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open SHEUnified.Group24 Unified.Theory07
set_option maxRecDepth 12000
set_option maxHeartbeats 250000
set_option exponentiation.threshold 1024
attribute [local irreducible] Joint104.Shift.trials Joint104.Shift.tangent Joint104.Literal.Fixed.divInt

theorem mapM_mem {α β : Type} (f : α → Option β) {as : List α} {bs : List β}
    (h : as.mapM f = some bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, f a = some b := by
  induction as generalizing bs with
  | nil => simp [List.mapM_nil] at h; subst bs; simp at hb
  | cons a as ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,vs,hvs,rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl|hm
    · exact ⟨a,by simp,hv⟩
    · obtain ⟨x,hx,hf⟩ := ih hvs hm
      exact ⟨x,by simp [hx],hf⟩

theorem selected_mem (H : PowerSound) {l u : ℕ} {g : Angular.Family} {x y : Shift.Bound}
    {r : Option I} {cs : List (I × I)} {p : I × I} {i : ℕ}
    (he : Shift.evaluate l u g x y r = some cs) (hp : cs[i]? = some p) :
    0 < x.d ∧ 0 < y.d ∧ 0 < x.q ∧ 0 < y.q ∧
    ∃ s : ℚ, 0 < (s:ℝ) ∧ (l=0 → (x.n:ℝ)/x.d ≤ s) ∧ Mem p.1 s ∧
      Mem p.2 (max (R7Shift.charge s ((x.n:ℝ)/x.d) ((l:ℝ)/1000))
                   (R7Shift.charge s ((y.n:ℝ)/y.d) ((u:ℝ)/1000))) := by
  unfold Shift.evaluate at he
  simp [guard,Option.bind_eq_some_iff] at he
  obtain ⟨⟨_,_,_,_,hxd,hyd,hxq,hyq,_,_,_,_⟩,ts,_,ps,hps,rfl⟩ := he
  obtain ⟨q,hq,hqp⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hp)
  obtain ⟨t,_,ht⟩ := mapM_mem (Shift.tangent l u x y) hps hq
  change q = some p at hqp
  rw [hqp] at ht
  exact ⟨hxd,hyd,hxq,hyq,tangent_mem H hxd hyd ht⟩

#print axioms tangent_mem
#print axioms mapM_mem
#print axioms selected_mem
end L18Link19.Direct.TangentProof
end

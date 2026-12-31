import CatalogEntropyAll
import G04LossActual

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open CertBoxes
open CatalogLoss
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
attribute [local irreducible] Power.loss Power.retain Power.compute Power.grid Power.atBox Power.column

theorem option_mapM_mem {A B : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (h : xs.mapM f = some ys) {y : B} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    have e := Option.some.inj h
    subst ys
    contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    change (f x).bind (fun b => (xs.mapM f).bind (fun bs => some (b::bs))) = some ys at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨bs,hbs,h⟩ := h
    have e := Option.some.inj h
    subst ys
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨x,List.mem_cons_self,by simpa only [h] using hb⟩
    · obtain ⟨z,hz,hf⟩ := ih hbs h
      exact ⟨z,List.mem_cons_of_mem _ hz,hf⟩

theorem power_grid_mem {idx : ℕ} {t : I} (ht : t ∈ Power.grid idx) :
    ∃ T : ℝ, Mem t T := by
  rw [Power.grid,List.mem_append] at ht
  rcases ht with h | h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have hp' : p ∈ auxiliary.flatten := by
      cases e : auxiliary[idx]? with
      | none => simp [e] at hp
      | some l =>
        rw [e,Option.getD_some] at hp
        exact List.mem_flatten.mpr ⟨l,List.mem_of_getElem? e,hp⟩
    have hd := (positive_lists.2 p hp').2
    exact ⟨(p.1:ℝ)/p.2,(point_ok p.1).int (by exact_mod_cast hd)⟩
  · have e : t=one := by simpa using h
    exact ⟨1,e.symm ▸ one_ok⟩

/-- Every retained pair is an actual price and actual computed finite loss. -/
theorem retained_power {l u idx : ℕ} {w : Power.Kept}
    (hw : Power.retain l u idx = some w) {p : I × I} (hp : p∈w) :
    ∃ T : ℝ, 0<T ∧ L29Rows.finite T ((l:ℝ)/1000) ((u:ℝ)/1000) ∧
      Mem p.1 T ∧ Mem p.2 (L29Rows.cost T ((l:ℝ)/1000) ((u:ℝ)/1000)) := by
  let f : I → Option (Option (I×I)) := fun t =>
    (Power.loss 1 l u t).bind (fun z => some (z.map (fun c => (t,c))))
  rw [Power.retain] at hw
  change ((Power.grid idx).mapM f).bind (fun vs => some (vs.filterMap id)) = some w at hw
  rw [Option.bind_eq_some_iff] at hw
  obtain ⟨vs,hvs,h⟩ := hw
  have e := Option.some.inj h
  subst w
  obtain ⟨o,ho,hp'⟩ := List.mem_filterMap.mp hp
  have eo : o=some p := hp'
  subst o
  obtain ⟨t,ht,hf⟩ := option_mapM_mem hvs ho
  unfold f at hf
  cases h : Power.loss 1 l u t with
  | none => rw [h] at hf; simp only [Option.bind_none,Option.bind_some,Option.map_none,Option.some.injEq,reduceCtorEq] at hf
  | some o =>
    cases o with
    | none => rw [h] at hf; simp only [Option.bind_none,Option.bind_some,Option.map_none,Option.some.injEq,reduceCtorEq] at hf
    | some a =>
      rw [h] at hf
      have e : (t,a)=p := Option.some.inj (Option.some.inj hf)
      subst p
      obtain ⟨T,hT⟩ := power_grid_mem ht
      obtain ⟨hp,hfin,hm⟩ := finite_one_actual hT h
      exact ⟨T,hp,hfin,hT,hm⟩

theorem compute_retained {l u : ℕ} {w : Power.Window}
    (h : Power.compute l u = some w) :
    Power.retain l u 3 = some w.1 ∧ Power.retain l u 4 = some w.2.1 ∧
    Power.retain l u 7 = some w.2.2 := by
  rw [Power.compute] at h
  change ((if l<u ∧ u≤500 then some () else none : Option Unit).bind fun _ =>
    (Power.retain l u 3).bind fun a =>
    (Power.retain l u 4).bind fun b =>
    (Power.retain l u 7).bind fun c => some (a,b,c)) = some w at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,a,ha,b,hb,c,hc,h⟩ := h
  have e := Option.some.inj h
  subst w
  exact ⟨ha,hb,hc⟩

theorem selected_power_window {b : Fin 35} {c} (sel : Selected b c)
    {w : Power.Window} (hw : Power.atBox (Base.spec c).box = some w) :
    Power.compute (box b).lo (box b).hi = some w := by
  have he : Angular.edges[(Base.spec c).box]? = some (some ((box b).lo,(box b).hi)) := by
    change Angular.edges[c.1]? = _
    rw [sel.2.1]
    exact catalog_box_edges b
  rw [Power.atBox] at hw
  rw [he] at hw
  exact hw

#print axioms option_mapM_mem
#print axioms power_grid_mem
#print axioms retained_power
#print axioms compute_retained
#print axioms selected_power_window
end L18Link19.Direct
end

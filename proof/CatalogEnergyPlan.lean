import CatalogEnergyFamily

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07 SHEUnified.Group24
open CertBoxes
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
attribute [local irreducible] Energy.schedule Energy.family Energy.flatten Energy.atBox Power.power?

theorem energy_plan_sound {l u : ℕ} {plan : Energy.Plan} (h : Energy.schedule l u = some plan) :
    l<u ∧ u≤500 ∧ ∀ b fs, (b,fs)∈plan → ∀ f∈fs, EnergyFamilySound l u f := by
  let d := Forms.percent 160
  let ff (b : ℕ) : Option (ℕ × List Energy.Family) :=
    (Power.power? (divide (Forms.percent b) d) (Forms.percent 17)).bind fun q =>
      (Energy.ys.mapM (fun j : ℕ => Energy.family l u q (divInt (point j) 1000))).bind fun rows =>
        some (b,rows.filterMap id)
  rw [Energy.schedule] at h
  change ((if l<u ∧ u≤500 ∧ 0<d.lo then some () else none : Option Unit).bind fun _ =>
      Energy.bs.mapM ff) = some plan at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨v,hv,hplan⟩ := h
  have hg : l<u ∧ u≤500 ∧ 0<d.lo := by
    split at hv
    · assumption
    · contradiction
  refine ⟨hg.1,hg.2.1,?_⟩
  intro b fs hb f hf
  obtain ⟨b',hb',he⟩ := option_mapM_mem hplan hb
  unfold ff at he
  rw [Option.bind_eq_some_iff] at he
  obtain ⟨q,hq,he⟩ := he
  rw [Option.bind_eq_some_iff] at he
  obtain ⟨rows,hrows,he⟩ := he
  have ee := Option.some.inj he
  have eqfs : rows.filterMap id = fs := congrArg Prod.snd ee
  rw [← eqfs] at hf
  obtain ⟨o,ho,hof⟩ := List.mem_filterMap.mp hf
  have eqo : o=some f := hof
  subst o
  obtain ⟨j,hj,hfam⟩ := option_mapM_mem hrows ho
  have hbmem : Mem (Forms.percent b') ((b':ℝ)/100) := by
    simpa only [Int.cast_natCast] using mem_pc (b':ℤ)
  have hqmem := L06PowerLite.power_sound (hbmem.quot (mem_pc 160) hg.2.2) (mem_pc 17) hq
  have hymem : Mem (divInt (point j) 1000) ((j:ℝ)/1000) := by
    simpa only [Int.cast_natCast,Int.cast_ofNat] using (point_ok (j:ℤ)).int (d:=1000) (by decide)
  exact energy_family_sound hg.1.le hg.2.1 hqmem hymem hfam

def EnergyArgsSound (l u : ℕ) (r : Energy.Args) : Prop :=
  ∃ Y U A : ℝ, 0<Y ∧ Y<1 ∧ 0<A ∧ Mem r.1 Y ∧
    Mem r.2.1 (height ((u:ℝ)/1000) Y) ∧
    Mem r.2.2.1 (linSlope ((u:ℝ)/1000) Y) ∧ linSlope ((u:ℝ)/1000) Y ≤ 1 ∧
    Mem r.2.2.2.1 U ∧ Mem r.2.2.2.2.1 A ∧
    Mem r.2.2.2.2.2 (Lzero A ((l:ℝ)/1000) ((u:ℝ)/1000))

theorem energy_flatten_sound {l u : ℕ} {p : Energy.Plan}
    (h : Energy.schedule l u = some p) {b : ℕ} {r : Energy.Args}
    (hr : (b,some r) ∈ Energy.flatten p) : EnergyArgsSound l u r := by
  obtain ⟨hlu,hu,H⟩ := energy_plan_sound h
  rw [Energy.flatten,List.mem_flatMap] at hr
  obtain ⟨bf,hbf,hr⟩ := hr
  rcases bf with ⟨b',fs⟩
  simp only [List.mem_cons] at hr
  rcases hr with h0 | hr
  · have e := congrArg Prod.snd h0
    contradiction
  rw [List.mem_flatMap] at hr
  obtain ⟨f,hf,hr⟩ := hr
  rcases f with ⟨y,h,k,cs⟩
  rw [List.mem_flatMap] at hr
  obtain ⟨v,hv,hr⟩ := hr
  rw [List.mem_map] at hr
  obtain ⟨ac,hac,he⟩ := hr
  rcases ac with ⟨a,c⟩
  have er : (y,h,k,Forms.percent v,a,c)=r := Option.some.inj (congrArg Prod.snd he)
  subst r
  obtain ⟨Y,hY,hY',hy,hh,hk,hks,H'⟩ := H b' fs hbf (y,h,k,cs) hf
  obtain ⟨A,hA,ha,hc⟩ := H' (a,c) hac
  have hv : Mem (Forms.percent v) ((v:ℝ)/100) := by
    simpa only [Int.cast_natCast] using mem_pc (v:ℤ)
  exact ⟨Y,(v:ℝ)/100,A,hY,hY',hA,hy,hh,hk,hks,hv,ha,hc⟩

theorem selected_energy_plan {b : Fin 35} {c} (sel : Selected b c)
    {p : Energy.Plan} (hp : Energy.atBox (Base.spec c).box = some p) :
    Energy.schedule (box b).lo (box b).hi = some p := by
  have he : Angular.edges[(Base.spec c).box]? = some (some ((box b).lo,(box b).hi)) := by
    change Angular.edges[c.1]? = _
    rw [sel.2.1]
    exact catalog_box_edges b
  rw [Energy.atBox,he] at hp
  exact hp

#print axioms energy_plan_sound
#print axioms energy_flatten_sound
#print axioms selected_energy_plan
end L18Link19.Direct
end

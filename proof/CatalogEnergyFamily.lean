import CatalogPowerRetain

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07 SHEUnified.Group24
open CatalogLoss
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
attribute [local irreducible] Energy.family Power.power? Power.loss Power.beta

def EnergyFamilySound (l u : ℕ) (f : Energy.Family) : Prop :=
  ∃ Y : ℝ, 0<Y ∧ Y<1 ∧ Mem f.1 Y ∧
    Mem f.2.1 (height ((u:ℝ)/1000) Y) ∧
    Mem f.2.2.1 (linSlope ((u:ℝ)/1000) Y) ∧ linSlope ((u:ℝ)/1000) Y ≤ 1 ∧
    ∀ ac ∈ f.2.2.2, ∃ A : ℝ, 0<A ∧ Mem ac.1 A ∧ Mem ac.2 (Lzero A ((l:ℝ)/1000) ((u:ℝ)/1000))

theorem energy_family_sound {l u : ℕ} (hlu : l≤u) (hu : u≤500)
    {q y : I} {Q Y : ℝ} (hq : Mem q Q) (hy : Mem y Y)
    {f : Energy.Family} (hf : Energy.family l u q y = some (some f)) :
    EnergyFamilySound l u f := by
  let p := Power.beta u
  let P : ℝ := (u:ℝ)/1000
  let two := point 2
  let δ := add two (neg y)
  let ff (h : I) (t : ℕ) : Option (Option (I×I)) :=
    (Power.power? (mul (mul h q) (Forms.percent t)) (add (divide one p) (neg one))).bind fun z =>
      (Power.loss 0 l u (divide z p)).bind fun c => some (c.map (fun c => (divide z p,c)))
  let slope (h : I) := mul h (add one (divide (mul (mul two p) (add one (neg y))) δ))
  rw [Energy.family] at hf
  change ((if 0<y.lo ∧ y.hi<S ∧ 0<p.lo ∧ 0<δ.lo then some () else none : Option Unit).bind fun _ =>
    (Power.power? (mul y δ) p).bind fun h =>
      if (slope h).hi > S then some none else
        (Energy.ts.mapM (ff h)).bind fun cs => some (some (y,h,slope h,cs.filterMap id))) = some (some f) at hf
  rw [Option.bind_eq_some_iff] at hf
  obtain ⟨v,hg,hf⟩ := hf
  have guard : 0<y.lo ∧ y.hi<S ∧ 0<p.lo ∧ 0<δ.lo := by
    split at hg
    · assumption
    · contradiction
  rw [Option.bind_eq_some_iff] at hf
  obtain ⟨h,hpow,hf⟩ := hf
  by_cases hcut : (slope h).hi > S
  · rw [if_pos hcut] at hf
    simp only [Option.some.injEq,reduceCtorEq] at hf
  rw [if_neg hcut,Option.bind_eq_some_iff] at hf
  obtain ⟨cs,hcs,hf⟩ := hf
  have he := Option.some.inj (Option.some.inj hf)
  subst f
  have hp : Mem p P := TangentProof.beta_mem u
  have hY : 0<Y := TangentProof.mem_pos hy guard.1
  have hY' : Y<1 := by
    apply hy.2.trans_lt
    change ((y.hi:ℝ)/2^224)<1
    rw [div_lt_iff₀ (by positivity),one_mul]
    have hh : (y.hi:ℝ)<(S:ℝ) := by exact_mod_cast guard.2.1
    rwa [show (S:ℝ)=2^224 by norm_num [S]] at hh
  have hδ : Mem δ (2-Y) := two_ok.sub hy
  have hh : Mem h (height P Y) := L06PowerLite.power_sound (hy.mul hδ) hp hpow
  have hs : Mem (slope h) (linSlope P Y) := by
    exact hh.mul (one_ok.add (((two_ok.mul hp).mul (one_ok.sub hy)).quot hδ guard.2.2.2))
  have hsp : linSlope P Y ≤ 1 := by
    apply hs.2.trans
    change (((slope h).hi:ℝ)/2^224)≤1
    rw [div_le_iff₀ (by positivity),one_mul]
    have he : ((slope h).hi:ℝ)≤(S:ℝ) := by exact_mod_cast le_of_not_gt hcut
    rwa [show (S:ℝ)=2^224 by norm_num [S]] at he
  refine ⟨Y,hY,hY',hy,hh,hs,hsp,?_⟩
  intro ac hac
  obtain ⟨o,ho,ho'⟩ := List.mem_filterMap.mp hac
  have e : o=some ac := ho'
  subst o
  obtain ⟨t,ht,hret⟩ := option_mapM_mem hcs ho
  unfold ff at hret
  rw [Option.bind_eq_some_iff] at hret
  obtain ⟨z,hz,hret⟩ := hret
  rw [Option.bind_eq_some_iff] at hret
  obtain ⟨c,hc,hret⟩ := hret
  cases c with
  | none => simp only [Option.map_none,Option.some.injEq,reduceCtorEq] at hret
  | some c =>
    have he : (divide z p,c)=ac := Option.some.inj (Option.some.inj hret)
    subst ac
    have htmem : Mem (Forms.percent t) ((t:ℝ)/100) := by simpa only [Int.cast_natCast] using mem_pc (t:ℤ)
    have hm := L06PowerLite.power_sound ((hh.mul hq).mul htmem)
      ((one_ok.quot hp guard.2.2.1).sub one_ok) hz
    let A := ((height P Y * Q * ((t:ℝ)/100))^(1/P-1))/P
    have hA : Mem (divide z p) A := hm.quot hp guard.2.2.1
    obtain ⟨hAp,_,_,hcost,_⟩ := loss_sound hA hc
    have hh0 : (PowersFull.L 0 A ((l:ℝ)/1000) P).toReal = Lzero A ((l:ℝ)/1000) P := by
      rw [PowersFull.L_zero A (by positivity) (by unfold P; exact div_le_div_of_nonneg_right (by exact_mod_cast hlu) (by norm_num)) (by
        have he : (u:ℝ)≤500 := by exact_mod_cast hu
        unfold P
        linarith),EReal.toReal_coe]
    rw [hh0] at hcost
    exact ⟨A,hAp,hA,hcost⟩

#print axioms energy_family_sound
end L18Link19.Direct
end

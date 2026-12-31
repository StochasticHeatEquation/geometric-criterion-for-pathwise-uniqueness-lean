import L18A21Mask
import L18A21Endpoint

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 1024

open Theory01.Usage Theory01.Framing CertBoxes
open Theory01.Panel49 (ChoiceWords)
open Literal.Selection
def Selected (i : Fin 35) (c : ChoiceWords) : Prop :=
  c ∈ specs ∧ c.1 = (box i).id ∧ Angular.Endpoints c ∧ (Base.spec c).family = -1

def AtRow (i : Fin 35) := HasRow (bottom i) (top i)

def FixedClaim (ok : Spec → Bool) (val : ℕ → ℕ → ℤ) : Prop :=
  ∀ i c, Selected i c → 34 ≤ (Base.spec c).choice → (Base.spec c).choice < 767 →
    ok (Base.spec c) = true → AtRow i (val (Base.spec c).choice)

structure CatalogRest : Prop where
  forms : FixedClaim Forms.casesOf Forms.lower
  supplement : FixedClaim Supplement.includeRow Supplement.lower
  heat : FixedClaim Heat.includeRow Heat.lower
  arc : FixedClaim Arc.includeRow Arc.lower
  entropy : ∀ i c, Selected i c → 767 ≤ (Base.spec c).choice →
    (Base.spec c).choice < 888 → AtRow i (Entropy.lower (Base.spec c))
  power : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      (Base.spec c).choice < 888 + Power.size w →
      ∀ col, Power.column w ((Base.spec c).choice-888) = some col →
        AtRow i (fun j => (col j).lo)
  energy : ∀ i c, Selected i c → 888 ≤ (Base.spec c).choice →
    ∀ w, Power.atBox (Base.spec c).box = some w →
      888 + Power.size w ≤ (Base.spec c).choice →
      ∀ p, Energy.atBox (Base.spec c).box = some p →
      ∀ col, Energy.column Energy.arcs p ((Base.spec c).choice-(888+Power.size w)) = some col →
        AtRow i (fun j => (col j).lo)

theorem dispatch_fixed (h : CatalogRest) {i c} (sel : Selected i c)
    (hk : 34 ≤ (Base.spec c).choice) (hl : (Base.spec c).choice < 767) :
    AtRow i (Pool.lower (Base.spec c)) := by
  let s := Base.spec c
  have e : s.family = -1 := sel.2.2.2
  have e' : Pool.fixed s = true := by simp [Pool.fixed,e,show s.choice < 767 from hl]
  by_cases f : Forms.casesOf s = true
  · rw [show Pool.lower s = Forms.lower s.choice from funext (fun j => by
      simp only [Pool.lower,f,↓reduceIte])]
    exact h.forms i c sel hk hl f
  by_cases g : Supplement.includeRow s = true
  · rw [show Pool.lower s = Supplement.lower s.choice from funext (fun j => by
      simp only [Pool.lower,Bool.false_eq_true,f,g,↓reduceIte])]
    exact h.supplement i c sel hk hl g
  by_cases j : Heat.includeRow s = true
  · rw [show Pool.lower s = Heat.lower s.choice from funext (fun t => by
      simp only [Pool.lower,Bool.false_eq_true,f,g,j,↓reduceIte])]
    exact h.heat i c sel hk hl j
  have a : Arc.includeRow s = true := by
    have z := Pool.partition s
    cases ha : Arc.includeRow s
    · simp [e',f,g,j,ha] at z
    · rfl
  rw [show Pool.lower s = Arc.lower s.choice from funext (fun t => by
    simp only [Pool.lower,Bool.false_eq_true,f,g,j,↓reduceIte])]
  exact h.arc i c sel hk hl a

theorem dispatch_rows (base : ∀ q p k, k < 34 → HasRow q p (coefficient k))
    (rest : CatalogRest) : PlainRows := by
  intro i c hc hi he hf f hp
  have sel : Selected i c := ⟨hc,hi,he,hf⟩
  let s := Base.spec c
  change Base.plain s = some f at hp
  change AtRow i f
  by_cases h : s.choice < 888
  · have eq : Base.endpoint s = f := Option.some.inj ((show some (Base.endpoint s) = Base.plain s by
      simp [Base.plain,h]).trans hp)
    rw [← eq]
    by_cases h' : s.choice < 767
    · rw [show Base.endpoint s = Pool.lower s from funext fun _ => ite_eq_left h']
      by_cases h'' : s.choice < 34
      · have a : s.family = -1 := hf
        have b : Forms.casesOf s = true := by simp [Forms.casesOf,a,h'']
        have ep : Pool.lower s = coefficient s.choice := by
          funext j; simp only [Pool.lower,b,Forms.lower,h'',↓reduceIte]
        rw [ep]
        exact base _ _ _ h''
      exact dispatch_fixed rest sel (le_of_not_gt h'') h'
    rw [show Base.endpoint s = Entropy.lower s from funext fun _ => ite_eq_right h']
    exact rest.entropy i c sel (le_of_not_gt h') h
  cases hw : Power.atBox s.box with
  | none => simp [Base.plain,h,hw] at hp
  | some w =>
    by_cases hl : s.choice < 888 + Power.size w
    · cases hu : Power.column w (s.choice-888) with
      | none => simp [Base.plain,h,hw,hl,hu] at hp
      | some col =>
        simp [Base.plain,h,hw,hl,hu] at hp
        rw [← hp]
        exact rest.power i c sel (le_of_not_gt h) w hw hl col hu
    cases hb : Energy.atBox s.box with
    | none => simp [Base.plain,h,hw,hl,hb] at hp
    | some p =>
      cases hu : Energy.column Energy.arcs p (s.choice-(888+Power.size w)) with
      | none => simp [Base.plain,h,hw,hl,hb,hu] at hp
      | some col =>
        simp [Base.plain,h,hw,hl,hb,hu] at hp
        rw [← hp]
        exact rest.energy i c sel (le_of_not_gt h) w hw (le_of_not_gt hl) p hb col hu

#print axioms dispatch_fixed
#print axioms dispatch_rows
end L18Link19.Direct
end

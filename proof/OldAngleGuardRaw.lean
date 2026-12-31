import OldAngleGuardActual

/-! The raw angular fractions and the selected table family give the same
ordinary key. Keep the exact output angle, both denominator pairs and the
one knot function selected by the old operand. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge.Actual
open Joint104
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def fraction (v : Raw.Fraction) : ℚ := (v.1:ℚ)/v.2
def rawKey (r : Raw.Input) : L29Grid.Key :=
  ⟨fraction r.b,fraction r.w,fraction r.a,fraction r.b0,fraction r.lam⟩
def rawAngle (r : Raw.Input) : Theory05.Table.Angle :=
  ⟨r.j,r.number,r.n.1,r.n.2,r.major.1,r.major.2,r.s⟩
def rawEpsilon (r : Raw.Input) : ℚ := (r.eps.1:ℚ)/r.eps.2

variable {r : Raw.Input} {x : Angular.Entry} {g : Angular.Family}
  {e : Literal.Angular.Extent} {f : ℕ → ℕ}

theorem fraction_eq {a q : ℤ} {v : Raw.Fraction}
    (hq : 0 < q) (h : Raw.equal a q v) : (a:ℚ)/q = fraction v := by
  have hv := h.1
  rw [fraction,div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h.2

theorem binds (hr : Raw.relate r x) (hg : Angular.family x.out.family = some g) :
    Raw.Binds r g x := by
  obtain ⟨g',hg',h⟩ := hr
  have hkey : x.out.family = r.number := congrArg Prod.snd h.2.2.2.2.2.2.2.1
  rw [hkey,hg'] at hg
  have e : g' = g := Option.some.inj hg
  exact e ▸ h

theorem key_eq (hr : Raw.relate r x) (hg : Angular.family x.out.family = some g) :
    key (fam g) = rawKey r := by
  obtain ⟨hq,_,hb,hw,ha,hB,hl,_⟩ := binds hr hg
  simp only [key,rawKey,fam]
  rw [fraction_eq hq hb,fraction_eq hq hw,fraction_eq hq ha,fraction_eq hq hB,fraction_eq hq hl]

theorem angle_eq (hr : Raw.relate r x) : angle x.out = rawAngle r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,hn,_,hm,hs⟩ := hr
  have hj : x.out.j = r.j := congrArg Prod.fst hk
  have hg : x.out.family = r.number := congrArg Prod.snd hk
  have h₁ : x.out.n = r.n.1 := congrArg Prod.fst hn
  have h₂ : x.out.nd = r.n.2 := congrArg Prod.snd hn
  have h₃ : x.out.a = r.major.1 := congrArg Prod.fst hm
  have h₄ : x.out.ad = r.major.2 := congrArg Prod.snd hm
  rw [angle,rawAngle,hj,hg,h₁,h₂,h₃,h₄,hs]

theorem epsilon_eq (hr : Raw.relate r x) : epsilon (entry x) = rawEpsilon r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hr
  have h₁ : x.eps = r.eps.1 := congrArg Prod.fst he
  have h₂ : x.ed = r.eps.2 := congrArg Prod.snd he
  change (x.eps:ℚ)/x.ed = (r.eps.1:ℚ)/r.eps.2
  rw [h₁,h₂]

theorem common_den (hr : Raw.relate r x) (hg : Angular.family x.out.family = some g) :
    (Literal.Angular.guardOf x g).q = g.q*((r.n.2:ℤ)*r.eps.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,hn,he,_⟩ := binds hr hg
  have h₁ : x.out.nd = r.n.2 := congrArg Prod.snd hn
  have h₂ : x.ed = r.eps.2 := congrArg Prod.snd he
  change g.q*((x.out.nd:ℤ)*x.ed) = _
  rw [h₁,h₂]

theorem raw_intervals_eq (hr : Raw.relate r x) (h : Evidence x g e f) :
    let u := Literal.Angular.guardOf x g
    interval (Literal.Angular.rat u.b u.q) = L29Grid.ri (rawKey r).b ∧
    interval (Literal.Angular.rat u.w u.q) = L29Grid.ri (rawKey r).w ∧
    interval (Literal.Angular.rat u.a u.q) = L29Grid.ri (rawKey r).a ∧
    interval (Literal.Angular.rat u.b0 u.q) = L29Grid.ri (rawKey r).B ∧
    interval (Literal.Angular.rat u.lam u.q) = L29Grid.ri (rawKey r).l ∧
    interval (Literal.Angular.rat u.n u.q) = L29Grid.ri ((r.n.1:ℚ)/r.n.2) ∧
    interval (Literal.Angular.rat u.eps u.q) = L29Grid.ri (rawEpsilon r) := by
  have hn : (x.out.n,x.out.nd) = r.n := (binds hr h.family).2.2.2.2.2.2.2.2.1
  rw [← key_eq hr h.family,← epsilon_eq hr,← hn]
  exact raw_intervals h.converted.scaled

theorem raw_domain (hr : Raw.relate r x) (h : Evidence x g e f)
    {k : ℕ} (hk : k ≤ e.count.toNat) (second : Bool) :
    let z := Literal.AngularCompletion.gaussian (Literal.AngularCompletion.nodeArgument k second)
    0 < (Literal.Angular.guardOf x g).q ∧ 0 < (add one (betaI r.j)).lo ∧
    0 < (add one (mul (L29Grid.ri (rawKey r).w) (interval z))).lo := by
  have hj : x.out.j = r.j := congrArg Theory05.Table.Angle.j (angle_eq hr)
  rw [← key_eq hr h.family,← hj]
  exact h.domains k hk second

theorem raw_guard (hr : Raw.relate r x) (h : Evidence x g e f) :
    L29Grid.active (rawKey r) r.j →
    Theory05.D (rawKey r).bare / (4*112^2*(1-(rawKey r).bare.b)) ≤ (rawEpsilon r:ℝ) := by
  have hj : x.out.j = r.j := congrArg Theory05.Table.Angle.j (angle_eq hr)
  rw [← key_eq hr h.family,← epsilon_eq hr,← hj]
  exact h.converted.admissible.guard

theorem raw_cutoff (hr : Raw.relate r x) (h : Evidence x g e f) :
    Theory05.Cutoff (L29Grid.param (rawKey r) r.j) ((e.count.toNat:ℝ)/128) := by
  have hj : x.out.j = r.j := congrArg Theory05.Table.Angle.j (angle_eq hr)
  rw [← key_eq hr h.family,← hj]
  exact h.converted.cutoff

theorem raw_compatible (hr : Raw.relate r x) (h : Evidence x g e f) :
    Theory05.Fixed.compatible (literalCoeff (Literal.Angular.guardOf x g) e)
      (Theory05.Universal.general_used r.j (L29Grid.param (rawKey r) r.j)) := by
  have hj : x.out.j = r.j := congrArg Theory05.Table.Angle.j (angle_eq hr)
  rw [← key_eq hr h.family,← hj]
  exact literal_compatible (fragment h.allowed h.scalar h.operand)

theorem raw_knots (hr : Raw.relate r x) (h : Evidence x g e f) :
    0 < r.j → ∀ i ≤ 8192, Theory05.meets r.j i (f i) := by
  have hj : x.out.j = r.j := congrArg Theory05.Table.Angle.j (angle_eq hr)
  rw [← hj]
  exact h.converted.powers_ok

set_option pp.fullNames true
#check @fraction_eq
#print axioms fraction_eq
#check @binds
#print axioms binds
#check @key_eq
#print axioms key_eq
#check @angle_eq
#print axioms angle_eq
#check @epsilon_eq
#print axioms epsilon_eq
#check @common_den
#print axioms common_den
#check @raw_intervals_eq
#print axioms raw_intervals_eq
#check @raw_domain
#print axioms raw_domain
#check @raw_guard
#print axioms raw_guard
#check @raw_cutoff
#print axioms raw_cutoff
#check @raw_compatible
#print axioms raw_compatible
#check @raw_knots
#print axioms raw_knots
end L29Grid.OldAngleSemantic.GuardBridge.Actual

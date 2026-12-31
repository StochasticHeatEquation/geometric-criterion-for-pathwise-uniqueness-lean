import Unified.Joint104.AllEnergy
import Unified.Joint104.AllPowers
import Unified.Joint104.AllDerived

namespace Joint104.Base
open Theory01 Theory01.Framing Theory01.Usage
set_option linter.unusedSimpArgs false

/-- No external rank or cutoff counts. Each address after entropy is
resolved using the computed length of the preceding retained grids. -/
def plain (s : Literal.Selection.Spec) : Option (Nat → Int) := do
  if s.choice < 888 then return endpoint s
  let w ← Power.atBox s.box
  if s.choice < 888 + Power.size w then
    let col ← Power.column w (s.choice-888)
    return fun j => (col j).lo
  let p ← Energy.atBox s.box
  let col ← Energy.column Energy.arcs p (s.choice-(888+Power.size w))
  return fun j => (col j).lo

def FitsLower (z : Line) (f : Nat → Int) := ∀ i : Fin 19,
  z.value i * 2^224 ≤ f i.val * 2^z.exponent ∧
  f i.val * 2^z.exponent < (z.value i+1)*2^224

theorem aligned {c v z} {f : Nat → Int} (hv : Same c v z)
    (e : ∀ i : Fin 19, z.lower i = f i.val) : FitsLower z f := by
  intro i
  obtain ⟨eq,lo,hi⟩ := hv.2.2.2.2 i
  rw [← e,← eq]
  exact ⟨lo,hi⟩

def Lower (z : Line) (out : Option (Nat → Int)) : Prop :=
  ∃ f, out = some f ∧ FitsLower z f

theorem plain_ok {s : Literal.Selection.Spec} {c₀ v z} (hv : Same c₀ v z) (hs : s.family = -1)
    (a : agreeing s z = true) (b : Power.agrees s z = true)
    (c : Energy.energies s z = true) : Lower z (plain s) := by
  by_cases he : s.choice < 888
  · exact ⟨endpoint s,by simp [plain,he],aligned hv (derived a ⟨hs,he⟩)⟩
  have h : s.family = -1 ∧ 888 ≤ s.choice := ⟨hs,by omega⟩
  simp only [Power.agrees,ite_eq_left h] at b
  simp only [Energy.energies,ite_eq_left h] at c
  cases ew : Power.bank s.box with
  | none => simp [ew] at b
  | some w =>
    have hw := Power.bank_eq ew
    by_cases cut : s.choice < 888 + Power.size w
    · cases ec : Power.column w (s.choice-888) with
      | none => simp [ew,cut,ec] at b
      | some f =>
        simp [ew,cut,ec] at b
        exact ⟨fun j => (f j).lo,by simp [plain,he,hw,cut,ec],aligned hv (Power.same_iff.mp b)⟩
    · cases ep : Energy.plans s.box with
      | none => simp [ew,ep] at c
      | some p =>
        have hp := Energy.plans_eq ep
        cases ec : Energy.column Energy.arcs p (s.choice-(888+Power.size w)) with
        | none => simp [ew,ep,cut,ec] at c
        | some f =>
          simp [ew,ep,cut,ec] at c
          refine ⟨fun j => (f j).lo,by simp [plain,he,hw,cut,hp,ec],?_⟩
          simp only [Energy.within,List.all_eq_true,decide_eq_true_eq] at c
          exact fun i => c i (List.mem_finRange i)

theorem plain_record {i c s v z} (h : RecordAt specs rows i c s v)
    (hz : lines[i]? = some z) (hv : Same c v z) (hf : c.2.2.1 = -1) : Lower z (plain (spec c)) :=
  plain_ok hv hf (atScan agreeingAll h.choice hz) (atScan agreesAll h.choice hz)
    (atScan energiesAll h.choice hz)

#print axioms plain_record
end Joint104.Base

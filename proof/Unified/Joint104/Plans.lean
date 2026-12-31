import Unified.Joint104.Energy0_110
import Unified.Joint104.Energy0_180
import Unified.Joint104.Energy110_180
import Unified.Joint104.Energy180_240
import Unified.Joint104.Energy180_295
import Unified.Joint104.Energy240_280
import Unified.Joint104.Energy260_315
import Unified.Joint104.Energy280_295
import Unified.Joint104.Energy280_315
import Unified.Joint104.Energy295_315
import Unified.Joint104.Energy295_372
import Unified.Joint104.Energy315_322
import Unified.Joint104.Energy315_340
import Unified.Joint104.Energy322_334
import Unified.Joint104.Energy322_340
import Unified.Joint104.Energy340_350
import Unified.Joint104.Energy340_372
import Unified.Joint104.Energy372_410
import Unified.Joint104.Energy372_435
import Unified.Joint104.Energy410_435
import Unified.Joint104.Energy435_500
import Unified.Joint104.EnergyArcs
import Unified.Joint104.Windows
namespace Joint104.Energy
open Literal.Selection Base
def plans : Nat → Option Plan
  | 1 => some p322_340
  | 2 => some p322_334
  | 3 => some p295_315
  | 4 => some p180_240
  | 5 => some p0_110
  | 6 => some p260_315
  | 7 => some p0_180
  | 8 => some p340_372
  | 10 => some p180_295
  | 11 => some p295_372
  | 12 => some p372_435
  | 13 => some p435_500
  | 14 => some p372_410
  | 15 => some p410_435
  | 16 => some p0_180
  | 17 => some p110_180
  | 18 => some p0_110
  | 19 => some p110_180
  | 20 => some p180_240
  | 21 => some p180_240
  | 22 => some p240_280
  | 23 => some p240_280
  | 24 => some p240_280
  | 25 => some p240_280
  | 26 => some p280_315
  | 27 => some p280_295
  | 28 => some p280_295
  | 29 => some p295_315
  | 30 => some p295_315
  | 31 => some p315_340
  | 32 => some p315_340
  | 33 => some p315_322
  | 34 => some p315_322
  | 35 => some p340_372
  | 36 => some p340_350
  | _ => none

def atBox (b : Nat) : Option Plan := do
  let some (l,u) ← Angular.edges[b]? | none
  schedule l u

theorem fromEdge {b l u} {w : Plan}
    (e : Angular.edges[b]? = some (some (l,u))) (h : schedule l u = some w) :
    atBox b = some w := by simp [atBox,e,h]

theorem plans_eq {b p} (h : plans b = some p) : atBox b = some p := by
  unfold plans at h
  split at h
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p322_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p322_334
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p0_110
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p260_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p0_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p340_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p180_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p295_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p372_435
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p435_500
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p372_410
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p410_435
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p0_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p110_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p0_110
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p110_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p280_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p280_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p280_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p315_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p315_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p315_322
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p315_322
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p340_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_p340_350
  · contradiction

def within (z : Line) (f : Nat → Literal.Fixed.I) :=
  (List.finRange 19).all fun i =>
    let l := (f i.val).lo * 2^z.exponent
    decide (z.value i * 2^224 ≤ l ∧ l < (z.value i+1)*2^224)

def energies (s : Spec) (z : Line) : Bool :=
  if s.family = -1 ∧ 888 ≤ s.choice then
    match Power.bank s.box,plans s.box with
    | some w,some p =>
      if s.choice < 888 + Power.size w then true
      else
        match column arcs p (s.choice-(888 + Power.size w)) with
        | none => false
        | some f => within z f
    | _,_ => false
  else true
end Joint104.Energy

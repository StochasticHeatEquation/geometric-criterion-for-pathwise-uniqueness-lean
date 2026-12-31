import Unified.Joint104.Power0_110
import Unified.Joint104.Power0_180
import Unified.Joint104.Power110_180
import Unified.Joint104.Power180_240
import Unified.Joint104.Power180_295
import Unified.Joint104.Power240_280
import Unified.Joint104.Power260_315
import Unified.Joint104.Power280_295
import Unified.Joint104.Power280_315
import Unified.Joint104.Power295_315
import Unified.Joint104.Power295_372
import Unified.Joint104.Power315_322
import Unified.Joint104.Power315_340
import Unified.Joint104.Power322_334
import Unified.Joint104.Power322_340
import Unified.Joint104.Power340_350
import Unified.Joint104.Power340_372
import Unified.Joint104.Power372_410
import Unified.Joint104.Power372_435
import Unified.Joint104.Power410_435
import Unified.Joint104.Power435_500
namespace Joint104.Power
open Literal.Selection Base
def bank : Nat → Option Window
  | 1 => some w322_340
  | 2 => some w322_334
  | 3 => some w295_315
  | 4 => some w180_240
  | 5 => some w0_110
  | 6 => some w260_315
  | 7 => some w0_180
  | 8 => some w340_372
  | 10 => some w180_295
  | 11 => some w295_372
  | 12 => some w372_435
  | 13 => some w435_500
  | 14 => some w372_410
  | 15 => some w410_435
  | 16 => some w0_180
  | 17 => some w110_180
  | 18 => some w0_110
  | 19 => some w110_180
  | 20 => some w180_240
  | 21 => some w180_240
  | 22 => some w240_280
  | 23 => some w240_280
  | 24 => some w240_280
  | 25 => some w240_280
  | 26 => some w280_315
  | 27 => some w280_295
  | 28 => some w280_295
  | 29 => some w295_315
  | 30 => some w295_315
  | 31 => some w315_340
  | 32 => some w315_340
  | 33 => some w315_322
  | 34 => some w315_322
  | 35 => some w340_372
  | 36 => some w340_350
  | _ => none

def atBox (b : Nat) : Option Window := do
  let some (l,u) ← Angular.edges[b]? | none
  compute l u

theorem fromEdge {b l u} {w : Window}
    (e : Angular.edges[b]? = some (some (l,u))) (h : compute l u = some w) :
    atBox b = some w := by simp [atBox,e,h]

theorem bank_eq {b w} (h : bank b = some w) : atBox b = some w := by
  unfold bank at h
  split at h
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w322_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w322_334
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w0_110
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w260_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w0_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w340_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w180_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w295_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w372_435
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w435_500
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w372_410
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w410_435
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w0_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w110_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w0_110
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w110_180
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w180_240
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w240_280
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w280_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w280_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w280_295
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w295_315
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w315_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w315_340
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w315_322
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w315_322
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w340_372
  · rw [← h]; exact fromEdge (by decide +kernel) exact_w340_350
  · contradiction

def agrees (s : Spec) (z : Line) : Bool :=
  if s.family = -1 ∧ 888 ≤ s.choice then
    match bank s.box with
    | none => false
    | some w =>
      if s.choice < 888 + size w then
        match column w (s.choice-888) with
        | none => false
        | some f => same z f
      else true
  else true

end Joint104.Power

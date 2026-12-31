import Unified.Theory01.Wire
import Unified.Theory01.Window

namespace Theory01.Block6
open Block5

def introBytes := octets 84
  0x7d6d697461627265767b6e696765625c0a796e69745c70756f72676e696765625c0a7d2e73746e65766520646e6120736563697274616d206c61767265746e49202e36206b636f6c427b6870617267617261705c []

def endBytes := octets 25 0x0a70756f7267646e655c0a7d6d697461627265767b646e655c []

theorem intro_text : introBytes.length = 84 ∧ introBytes.map Char.ofNat =
    "\\paragraph{Block 6. Interval matrices and events.}\n\\begingroup\\tiny\n\\begin{verbatim}".toList :=
  by decide +kernel

theorem end_text : endBytes.length = 25 ∧ endBytes.map Char.ofNat =
    "\\end{verbatim}\n\\endgroup\n".toList := by decide +kernel

/-- Fixed layout of the 38 environments. All 37 command strings are
checked. The last payload must consume the exact remaining length. -/
def bodies : Nat → List Nat → Option (List Nat)
  | 0, bs => if bs.length = 27758 then some bs else none
  | n+1, bs =>
    let rest := bs.drop 130801
    if rest.take 58 = gap then do
      let tail ← bodies n (rest.drop 58)
      return bs.take 130801 ++ tail
    else none

theorem step {front bs tail : List Nat} {n : Nat} (len : front.length = 130801)
    (h : bodies n bs = some tail) :
    bodies (n+1) (front ++ (gap ++ bs)) = some (front ++ tail) := by
  simp only [bodies,List.drop_left' len,List.take_left' len,List.take_left' gap_text.1,
    List.drop_left' gap_text.1,ite_true,h]
  rfl

theorem last {bs : List Nat} (len : bs.length = 27758) :
    bodies 0 bs = some bs := by simp [bodies,len]

def payload (bs : List Nat) :=
  let rest := bs.drop 84
  if bs.take 84 = introBytes ∧ rest.drop 4869541 = endBytes then
    bodies 37 (rest.take 4869541)
  else none

theorem payload_eq {bs : List Nat} (len : bs.length = 4869541) :
    payload (introBytes ++ (bs ++ endBytes)) = bodies 37 bs := by
  simp only [payload,List.take_left' intro_text.1,List.drop_left' intro_text.1,
    List.drop_left' len,List.take_left' len,eq_self,and_self,ite_true]

/-- Whitespace is removed only after concatenation. There is exactly one
initial state for the base-31 decoder. -/
def parseWords (bs : List Nat) : Option (List Nat) := do
  let raw ← payload bs
  unpack (normalize raw) 0 1

theorem parseWords_eq {bs rs ns} (p : payload bs = some rs) (d : Decode rs ns) :
    parseWords bs = some ns := by
  simp [parseWords,p,d.decoded]

end Theory01.Block6

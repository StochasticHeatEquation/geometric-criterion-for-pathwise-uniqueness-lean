import Unified.Theory01.ByteScan

namespace Theory01.Block5

/-- The exact TeX between two consecutive verbatim bodies. -/
def gap := octets 58
  0x7d6d697461627265767b6e696765625c0a796e69745c70756f72676e696765625c0a70756f7267646e655c0a7d6d697461627265767b646e655c []

theorem gap_text : gap.length = 58 ∧
    gap.map Char.ofNat =
      "\\end{verbatim}\n\\endgroup\n\\begingroup\\tiny\n\\begin{verbatim}".toList :=
  by decide +kernel

/-- The fixed layout of Block 5, not a general TeX reader. Check each
intervening command string, including line endings. The last body must
end at EOF of this window. No parsing state for base 31 is reset here. -/
def extract : Nat → List Nat → Option (List Nat)
  | 0, bs => if bs.length = 8347 then some bs else none
  | n+1, bs =>
    let rest := bs.drop 130801
    if rest.take 58 = gap then do
      let tail ← extract n (rest.drop 58)
      return bs.take 130801 ++ tail
    else none

theorem extract_step {front bs tail : List Nat} {n : Nat} (len : front.length = 130801)
    (h : extract n bs = some tail) :
    extract (n+1) (front ++ (gap ++ bs)) = some (front ++ tail) := by
  simp only [extract,List.drop_left' len,List.take_left' len,List.take_left' gap_text.1,
    List.drop_left' gap_text.1,ite_true,h]
  rfl

theorem extract_last {bs : List Nat} (len : bs.length = 8347) :
    extract 0 bs = some bs := by simp [extract,len]

def readWindow (bs : List Nat) := (extract 5 bs).map normalize

end Theory01.Block5

namespace Theory01.Block5

def heading := octets 65
  0x7d6d697461627265767b6e696765625c0a796e69745c70756f72676e696765625c0a7d2e73776f722065736142202e35206b636f6c427b6870617267617261705c []

def closing := octets 26 0x0a0a70756f7267646e655c0a7d6d697461627265767b646e655c []

theorem heading_text : heading.length = 65 ∧ heading.map Char.ofNat =
    "\\paragraph{Block 5. Base rows.}\n\\begingroup\\tiny\n\\begin{verbatim}".toList :=
  by decide +kernel

theorem closing_text : closing.length = 26 ∧
    closing.map Char.ofNat = "\\end{verbatim}\n\\endgroup\n\n".toList :=
  by decide +kernel

/-- The caller supplies the complete paragraph, ending immediately
before Block 6. No leading or trailing whitespace is stripped in advance. -/
def parse (bs : List Nat) : Option (List Char) :=
  let rest := bs.drop 65
  if bs.take 65 = heading ∧ rest.drop 662642 = closing then
    readWindow (rest.take 662642)
  else none

theorem parse_section {bs : List Nat} (len : bs.length = 662642) :
    parse (heading ++ (bs ++ closing)) = readWindow bs := by
  simp only [parse,List.take_left' heading_text.1,List.drop_left' heading_text.1,
    List.drop_left' len,List.take_left' len,eq_self,and_self,ite_true]

end Theory01.Block5

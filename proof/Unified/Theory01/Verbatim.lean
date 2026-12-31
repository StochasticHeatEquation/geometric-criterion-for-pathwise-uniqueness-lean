import Unified.Theory01.Window
import Unified.Theory01.Partition
import Unified.Theory01.SourceHead
import Unified.Theory01.Source00
import Unified.Theory01.Source01
import Unified.Theory01.Source02
import Unified.Theory01.Source03
import Unified.Theory01.Source04
import Unified.Theory01.Source05
import Unified.Theory01.Source06
import Unified.Theory01.Source07
import Unified.Theory01.Source08
import Unified.Theory01.Source09
import Unified.Theory01.Source10
import Unified.Theory01.Source11
import Unified.Theory01.Source12
import Unified.Theory01.Source13
import Unified.Theory01.Source14
import Unified.Theory01.Source15
import Unified.Theory01.Source16
import Unified.Theory01.Source17
import Unified.Theory01.Source18
import Unified.Theory01.Source19
import Unified.Theory01.Source20
import Unified.Theory01.Source21
import Unified.Theory01.Source22

/- External boundary: the exact byte slice [503469,1166202) from
a94dc3c528360573521310fe7d431c1853507414
unified-paper/review/.proof2game/target-591546ef7d072a9d/components/cert-instance-proof.tex
File SHA256 d950b8f2453fc146b8283b0e6ab643fd2398b622a84ab7966145557fa315fc3f
Slice SHA256 a290f5800e8f400dc5625478fff00085b4c796257ec44d86b49bb747f361678c
The Git identity and slice are external. Starting at the paragraph heading,
Lean checks the literal bytes, including all TeX commands and all LFs. -/
namespace Theory01.Block5
open Framing
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def body1 := ((blockHeada ++ block00a) ++ (block01a ++ (block02a ++ block03a)))
theorem size1 : body1.length = 130801 := by
  simp only [body1, List.length_append, len_blockHeada, len_block00a, len_block01a, len_block02a, len_block03a]

def body2 := ((block03b ++ (block04a ++ block05a)) ++ (block06a ++ (block07a ++ block08a)))
theorem size2 : body2.length = 130801 := by
  simp only [body2, List.length_append, len_block03b, len_block04a, len_block05a, len_block06a, len_block07a, len_block08a]

def body3 := ((block08b ++ (block09a ++ block10a)) ++ (block11a ++ (block12a ++ block13a)))
theorem size3 : body3.length = 130801 := by
  simp only [body3, List.length_append, len_block08b, len_block09a, len_block10a, len_block11a, len_block12a, len_block13a]

def body4 := ((block13b ++ block14a) ++ (block15a ++ (block16a ++ block17a)))
theorem size4 : body4.length = 130801 := by
  simp only [body4, List.length_append, len_block13b, len_block14a, len_block15a, len_block16a, len_block17a]

def body5 := ((block17b ++ (block18a ++ block19a)) ++ (block20a ++ (block21a ++ block22a)))
theorem size5 : body5.length = 130801 := by
  simp only [body5, List.length_append, len_block17b, len_block18a, len_block19a, len_block20a, len_block21a, len_block22a]

def body6 := block22b
theorem size6 : body6.length = 8347 := by
  simp only [body6, len_block22b]

def raw := body1 ++ (body2 ++ (body3 ++ (body4 ++ (body5 ++ body6))))
def window := body1 ++ (gap ++ (body2 ++ (gap ++ (body3 ++ (gap ++
  (body4 ++ (gap ++ (body5 ++ (gap ++ body6)))))))))
def paragraph := heading ++ (window ++ closing)

theorem raw_size : raw.length = 662352 := by
  simp only [raw,List.length_append,size1,size2,size3,size4,size5,size6]

theorem window_size : window.length = 662642 := by
  simp only [window,List.length_append,size1,size2,size3,size4,size5,size6,gap_text.1]

theorem paragraph_size : paragraph.length = 662733 := by
  rw [paragraph,List.length_append,List.length_append,heading_text.1,window_size,closing_text.1]

theorem extract_all : extract 5 window = some raw :=
  extract_step size1 (extract_step size2 (extract_step size3 (extract_step size4
    (extract_step size5 (extract_last size6)))))

theorem spelled : Spells raw (rows.flatMap String.toList) := by
  have h := (splice (splice (splice (splice spellHead (splice spell00 spell01)) (splice spell02 (splice spell03 spell04))) (splice (splice spell05 (splice spell06 spell07)) (splice spell08 (splice spell09 spell10)))) (splice (splice (splice spell11 (splice spell12 spell13)) (splice spell14 (splice spell15 spell16))) (splice (splice spell17 (splice spell18 spell19)) (splice spell20 (splice spell21 spell22)))))
  simp only [raw,body1,body2,body3,body4,body5,body6,rows,remainingRows,List.append_assoc] at h ⊢
  exact h

theorem parse_all : parse paragraph = some (rows.flatMap String.toList) := by
  rw [paragraph,parse_section window_size,readWindow,extract_all,Option.map_some,spelled.text]

#print axioms extract_all
#print axioms spelled
#print axioms parse_all
end Theory01.Block5

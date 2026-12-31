import Unified.Theory01.Support

/-! Literal extracts at a94dc3c528360573521310fe7d431c1853507414.
Block 2 range [1360,1368) and the other endpoint needed by a shifted
row. Blocks 4 and 5 share a zero-based group number. Block 6 is a
projection of a positive reference, not a verification of the event tape.
The extraction from TeX is outside this proof. -/
namespace Theory01.Sample
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def e1250 : Entry :=
  ⟨⟨1250,by decide⟩,(⟨322,by decide⟩,897),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-7,⟨25,by decide⟩⟩,⟨9,⟨100,by decide⟩⟩,⟨3,⟨100,by decide⟩⟩,⟨1600,⟨10201,by decide⟩⟩⟩,
   ⟨⟨107502848491,⟨68719476736,by decide⟩⟩,⟨1103793,⟨34359738368,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,8234833700089824⟩⟩

def e1360 : Entry :=
  ⟨⟨1360,by decide⟩,(⟨334,by decide⟩,897),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-7,⟨25,by decide⟩⟩,⟨9,⟨100,by decide⟩⟩,⟨3,⟨100,by decide⟩⟩,⟨1600,⟨10201,by decide⟩⟩⟩,
   ⟨⟨105808967745,⟨68719476736,by decide⟩⟩,⟨1103793,⟨34359738368,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,7943472781299114⟩⟩

def e1361 : Entry :=
  ⟨⟨1361,by decide⟩,(⟨334,by decide⟩,898),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-9,⟨25,by decide⟩⟩,⟨11,⟨50,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨1600,⟨10201,by decide⟩⟩⟩,
   ⟨⟨59051561659,⟨34359738368,by decide⟩⟩,⟨2421557,⟨68719476736,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,12321970798289180⟩⟩

def e1362 : Entry :=
  ⟨⟨1362,by decide⟩,(⟨334,by decide⟩,902),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-7,⟨25,by decide⟩⟩,⟨9,⟨100,by decide⟩⟩,⟨3,⟨100,by decide⟩⟩,⟨6400,⟨45369,by decide⟩⟩⟩,
   ⟨⟨115006609951,⟨68719476736,by decide⟩⟩,⟨1103793,⟨34359738368,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,11081407766771114⟩⟩

def e1363 : Entry :=
  ⟨⟨1363,by decide⟩,(⟨334,by decide⟩,903),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-9,⟨25,by decide⟩⟩,⟨11,⟨50,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨6400,⟨45369,by decide⟩⟩⟩,
   ⟨⟨122809131441,⟨68719476736,by decide⟩⟩,⟨2421557,⟨68719476736,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,14403089741281908⟩⟩

def e1364 : Entry :=
  ⟨⟨1364,by decide⟩,(⟨334,by decide⟩,908),
   ⟨true,⟨31,⟨100,by decide⟩⟩,⟨-9,⟨25,by decide⟩⟩,⟨11,⟨50,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨25,⟨196,by decide⟩⟩⟩,
   ⟨⟨133642693449,⟨68719476736,by decide⟩⟩,⟨2421557,⟨68719476736,by decide⟩⟩,⟨4,⟨1,by decide⟩⟩,1267000084510002⟩⟩

def e1365 : Entry :=
  ⟨⟨1365,by decide⟩,(⟨340,by decide⟩,6),
   ⟨false,⟨0,⟨1,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨-3,⟨5,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨686187,⟨10000000,by decide⟩⟩⟩,
   ⟨⟨226617403251,⟨68719476736,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨4,⟨1,by decide⟩⟩,10549345865582844⟩⟩

def e1366 : Entry :=
  ⟨⟨1366,by decide⟩,(⟨340,by decide⟩,7),
   ⟨false,⟨0,⟨1,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨686187,⟨10000000,by decide⟩⟩⟩,
   ⟨⟨233027683837,⟨68719476736,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨4,⟨1,by decide⟩⟩,11775245441093466⟩⟩

def e1367 : Entry :=
  ⟨⟨1367,by decide⟩,(⟨340,by decide⟩,8),
   ⟨false,⟨0,⟨1,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨3,⟨5,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨686187,⟨10000000,by decide⟩⟩⟩,
   ⟨⟨120928502659,⟨34359738368,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨4,⟨1,by decide⟩⟩,13634038383298536⟩⟩

def segment : List Entry := [e1360,e1361,e1362,e1363,e1364,e1365,e1366,e1367]

def selection : Shifted :=
  ⟨⟨789,by decide⟩,⟨2,by decide⟩,812,897,1,1,⟨322,by decide⟩,⟨334,by decide⟩,
   ⟨#[1862967261516,-3492463940192,0,-344911009596,-237988596621,0,0,0,0,197912092999,0,65970697666,977889903253,0,0,0,0,0,0],by decide⟩⟩

def packed : String := "70vXhZtbig41xyhnmewa83rhZvXdXP4thgVoeeH9znmfxzgEBzvatopt4CoZWpdqXe2"

def useSite : Use :=
  ⟨⟨2,by decide⟩,⟨49,by decide⟩,57,⟨0,by decide⟩,15,812,2522735795,822⟩

def dual : String := "80Gz2XzzYodDV3avxhhQn3qyYdns2e4lsutfV2h4sblqux1i4gloZg5n6idnbYUv6WYwebb1WBVYeukPbDaeqZxjDcDokVbVW1mDXVXhq5cPxXwYczq2dPrewwhyg3zPvoXonff6bQWeZpYv2"

def low := e1250
def high := e1360

def jobs : List (List Read) :=
  [low.reads, high.reads, selection.reads low high, useSite.reads selection.base] ++
    segment.map Entry.reads

theorem rawRow : decodeRow packed = some selection.row := by decide +kernel

theorem rawDual : ReadsPair dual useSite := by
  unfold ReadsPair
  decide +kernel

theorem order : InOrder 1360 1368 segment := by
  unfold InOrder
  decide +kernel

theorem aligned : Aligned selection low high useSite := by
  unfold Aligned
  decide +kernel

theorem checked : checkReads jobs = true := by decide +kernel

theorem witness :
    ∃ g : Archive jobs, Honors g ∧
      (∀ n, 1360 ≤ n → n < 1368 → ∃ e, segment[n-1360]? = some e ∧
        e.index.val = n ∧ Linked g e) ∧
      SharedUse g selection low high useSite ∧ decodeRow packed = some selection.row ∧
      ReadsPair dual useSite := by
  obtain ⟨g,h⟩ := checkReads_sound jobs checked
  refine ⟨g,h,linkedRange h order ?_,?_,rawRow,rawDual⟩
  · intro e he
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  · exact (share (v := selection.base) h (by simp [jobs]) (by simp [jobs])
      (by simp [jobs]) (by simp [jobs]) aligned).1

#print axioms rawDual
#print axioms rawRow
#print axioms order
#print axioms aligned
#print axioms checked
#print axioms witness
end Theory01.Sample

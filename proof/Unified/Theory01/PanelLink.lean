import Unified.Theory01.Bank
namespace Theory01.Panel49
open Sample
set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

/-- Only input tables supply the sampler. In particular we do not add
the earlier job claims or any use-site dependent values to its source. -/
def source : Source :=
  lookup ([.size useSite.box 822] ++ bank.rows.flatMap SourceRow.reads ++
    bank.angles.flatMap Entry.reads ++ segment.flatMap Entry.reads)

theorem verified : accepts source bank.jobs = true := by decide +kernel

theorem served : Served source bank.jobs := (accepts_iff _ _).mp verified

theorem previous : Served source fullJobs :=
  fun rs h => served rs (List.mem_append_right _ h)

def references : List (Fin 67 × Weight) :=
  events.flatMap fun x => match x.2 with
    | .dual m ps => ps.map fun p => (m,p)
    | _ => []

def isRow : Event → Bool
  | .row => true
  | _ => false

def isDual : Event → Bool
  | .dual .. => true
  | _ => false

theorem counts :
    (events.filter fun x => isRow x.2).length = 40 ∧
    (events.filter fun x => isDual x.2).length = 55 ∧
    references.length = 954 ∧
    (references.filter fun p => decide (p.2.1 < useSite.length)).length = 881 ∧
    (references.filter fun p => decide (useSite.length ≤ p.2.1)).length = 73 := by
  decide +kernel

/-- Every cited weight has its own absolute event position. The row
specification is addressed by box and index alone across all such events. -/
theorem joint :
    ∃ g : Archive bank.jobs, Honors g ∧ Complete bank g ∧
      (∀ s ∈ bank.rows, Stored g s) ∧
      (∀ e ∈ bank.angles, Linked g e) ∧
      (∀ y : Archive fullJobs, Honors y →
        ∀ a (p : unionOf (footprint fullJobs) a),
          ∃ q, g a q = y a p) ∧
      (∀ n, 1360 ≤ n → n < 1368 → ∃ e, segment[n-1360]? = some e ∧
        e.index.val = n ∧ Linked g e) := by
  obtain ⟨g,hg⟩ := served.archive
  refine ⟨g,hg,complete hg rowTests bandTests requestTests eventTests,
    fun _ h => stored hg rowTests h, fun _ h => linkAngle hg h,?_,linkedRange hg order ?_⟩
  · intro y hy a p
    obtain ⟨i,h⟩ := p
    have q : unionOf (footprint bank.jobs) a :=
      ⟨⟨i.val,List.mem_append_right _ i.property⟩,h⟩
    exact ⟨q,served.transport previous hg hy a q ⟨i,h⟩⟩
  · intro e he
    have h : e.reads ∈ jobs := List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have t : e.reads ∈ fullJobs := List.mem_append_left _ h
    exact List.mem_append_right _ t

#print axioms verified
#print axioms served
#print axioms previous
#print axioms counts
#print axioms joint
end Theory01.Panel49

import Unified.Theory14.KilledGap
import Unified.Theory14.KilledAtoms

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

open Unified.Theory14.Source

variable (R : ℝ) {f : Profile} {w : List Tag}

theorem frozen_at (hw : Ordered w) {t : ℝ≥0} (hs : crossing (drift L) R f w < (t : WithTop ℝ≥0)) :
    state (drift L) R f w t = left (drift L) R f w t := by
  let G := drift L
  obtain ⟨s,hcs,hst⟩ := WithTop.lt_iff_exists_coe_btwn.mp hs
  have hlt : s < t := WithTop.coe_lt_coe.mp hst
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨s,hlt⟩
  obtain ⟨r,he,hr⟩ := ((prior_eventually w t).and
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt) :
      ∀ᶠ r in 𝓝[<] t, s < r)).exists
  have hb := (crossing_le G R f hw r).mp (hcs.trans (WithTop.coe_lt_coe.mpr hr)).le
  rw [he] at hb
  rcases through_split t hw with e | ⟨p,_,_,e⟩
  · rw [state,left,e]
  · have hrun : run G R (initial f) (through t w) = run G R (initial f) (prior t w) := by
      rw [e]
      exact (List.foldl_append).trans (frozen G R hb [p])
    rw [state,left,hrun]

theorem unique_time (hw : Ordered w) {p q : Tag} (hp : p ∈ w) (hq : q ∈ w)
    (ht : p.2.1 = q.2.1) : p = q := by
  have h := at_mark hw hp
  rw [ht,at_mark hw hq] at h
  simpa using h.symm

variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω}
variable {i : ℤ} {A : Finset Raw}

def jumps (A : Finset Raw) (t : ℝ≥0) := ∑ p ∈ A, if p.1 ≤ t then p.2.1 / L.l else 0

theorem delta (hf : Nonneg D f) (h : Good L T (positive N) ω)
    (ha : ∀ p, p ∈ A ↔ (i,p) ∈ arrivals L N (stop (drift L) R T N f) (pre (drift L) R T N f) ω)
    (t : ℝ≥0) (ht : 0 < t) :
    post (drift L) R T N f (t,ω) i = pre (drift L) R T N f (t,ω) i +
      ∑ p ∈ A, if p.1 = t then p.2.1 / L.l else 0 := by
  let G := drift L
  let w := records L T N R ω
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  have hu (p) (hp : p ∈ A) := arrival_update G R hf h ((ha p).mp hp)
  by_cases hit : ∃ p ∈ A, p.1 = t
  · obtain ⟨p,hp,rfl⟩ := hit
    rw [Finset.sum_eq_single_of_mem p hp,ite_eq_left rfl]
    · simpa only [addMark,ite_true] using congrFun (hu p hp).2 i
    · intro q hq hn
      exact ite_eq_right (fun hq' => hn (congrArg Prod.snd
        (unique_time hw (hu q hq).1 (hu p hp).1 hq')))
  · rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (fun he => hit ⟨p,hp,he⟩)),add_zero]
    by_cases hs : crossing G R f w < (t : WithTop ℝ≥0)
    · exact congrFun (frozen_at L R hw hs) i
    change state G R f w t i = left G R f w t i
    by_contra hd
    obtain ⟨p,hp,he,hac,heq⟩ := change_at G R hf hw (t := t)
      (fun eq => hd (congrFun eq i))
    have hi : p.1 = i := by
      by_contra hn
      exact hd (by rw [heq,addMark,ite_eq_right hn,add_zero])
    have hm := (h.full_mem R p).mp hp
    subst t
    have harr : p ∈ arrivals L N (stop G R T N f) (pre G R T N f) ω := by
      refine ⟨hm.1,hm.2.2.2.2,hac.2.2.1,?_⟩
      have hstop : (p.2.1 : WithTop ℝ≥0) ≤ stop G R T N f ω := le_of_not_gt hs
      rw [ite_eq_left (And.intro ht hstop)]
      exact hac.2.2.2
    exact hit ⟨p.2,(ha _).mpr (by rw [← hi]; exact harr),rfl⟩
end Unified.Theory14.Killed

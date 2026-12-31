import Unified.Local16.CutMassTail
import Unified.Local16.Passage
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16

theorem cadlag_upper {f : ℝ≥0 → ℝ} (hc : IsCadlag f)
    (hj : ∀ t > 0, Function.leftLim f t ≤ f t) : UpperSemicontinuous f := by
  intro t b hb
  have hleft : Function.leftLim f t ≤ f t := by
    by_cases ht : t = 0
    · subst t
      rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => bot_le)]
    · exact hj _ (pos_of_ne_zero ht)
  rw [← nhdsLT_sup_nhdsGE,Filter.eventually_sup]
  refine ⟨(hc.tendsto_nhdsLT_leftLim t).eventually (gt_mem_nhds (hleft.trans_lt hb)),?_⟩
  have e : insert t (Ioi t) = Ici t := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  have h := continuousWithinAt_insert_self.mpr (hc.isRightContinuous t)
  rw [e] at h
  exact h.eventually (gt_mem_nhds hb)

def massFirst (f : ℝ≥0 → ℝ) (a : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  sInf (insert T (Iic T ∩ f ⁻¹' Ici a))

theorem massFirst_le (f : ℝ≥0 → ℝ) (a : ℝ) (T : ℝ≥0) :
    massFirst f a T ≤ T := csInf_le (OrderBot.bddBelow _) (mem_insert ..)

theorem massFirst_mem {f : ℝ≥0 → ℝ} {a : ℝ} {T : ℝ≥0}
    (hc : UpperSemicontinuous f) :
    massFirst f a T ∈ insert T (Iic T ∩ f ⁻¹' Ici a) := by
  apply IsClosed.csInf_mem
  · exact (isClosed_Iic.inter (hc.isClosed_preimage a)).insert _
  · exact ⟨T,mem_insert ..⟩
  · exact OrderBot.bddBelow _
  
theorem massFirst_pre {f : ℝ≥0 → ℝ} {a : ℝ} {T s : ℝ≥0}
    (hs : s < massFirst f a T) : f s < a := by
  by_contra! h
  exact hs.not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨hs.le.trans (massFirst_le f a T),h⟩))

theorem massFirst_hit {f : ℝ≥0 → ℝ} {a : ℝ} {T : ℝ≥0}
    (hc : UpperSemicontinuous f) (hh : ∃ t ≤ T, a ≤ f t) :
    a ≤ f (massFirst f a T) := by
  rcases massFirst_mem (a := a) (T := T) hc with e|e
  · obtain ⟨t,ht,ha⟩ := hh
    have hle : massFirst f a T ≤ t := csInf_le (OrderBot.bddBelow _) (Or.inr ⟨ht,ha⟩)
    have et : t = T := le_antisymm ht (by simpa only [e] using hle)
    rw [e,← et]; exact ha
  · exact e.2

theorem massFirst_le_iff {f : ℝ≥0 → ℝ} {a : ℝ} {r T : ℝ≥0}
    (hc : UpperSemicontinuous f) (hr : r < T) :
    massFirst f a T ≤ r ↔ ∃ t ≤ r, a ≤ f t := by
  constructor
  · intro h
    rcases massFirst_mem (a := a) (T := T) hc with e|e
    · exact (hr.not_ge (by simpa only [e] using h)).elim
    · exact ⟨_,h,e.2⟩
  · rintro ⟨t,ht,ha⟩
    exact (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨ht.trans hr.le,ha⟩)).trans ht

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X Y : Paths.Process Ω} {a : ℝ} {T : ℝ≥0}

theorem massFirst_stop [F.IsComplete P]
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w))
    (jump : ∀ᵐ w ∂P, ∀ t > 0, Function.leftLim (massDifference X Y w) t ≤ massDifference X Y w t) :
    IsStoppingTime F (fun w => ((massFirst (massDifference X Y w) a T) : WithTop ℝ≥0)) := by
  classical
  intro r
  by_cases hr : r < T
  · have read (n : ℕ) := massExceeds_countable (K := a-1/(n+1)) ad cad (zero_le : 0 ≤ r)
    choose E em ee using read
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (MeasurableSet.iInter em)
    filter_upwards [cad,jump,ae_all_iff.mpr ee] with w hw hj he
    have usc := cadlag_upper hw hj
    have hmax := UpperSemicontinuousOn.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le : 0 ≤ r)) isCompact_Icc (fun x hx b hb => (usc x b hb).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t,ht,h⟩ := hmax
    simp only [mem_iInter,mem_setOf_eq,WithTop.coe_le_coe]
    rw [massFirst_le_iff usc hr]
    symm
    constructor
    · intro hE
      refine ⟨t,ht.2,?_⟩
      by_contra! hn
      obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (show 0 < a - massDifference X Y w t by linarith)
      obtain ⟨s,hs,hs'⟩ := (he n).mpr (hE n)
      have hh : massDifference X Y w s ≤ massDifference X Y w t := h hs
      linarith
    · rintro ⟨s,hs,ha⟩ n
      exact (he n).mp ⟨s,⟨zero_le,hs⟩,by
        have hp : 0 < (1:ℝ)/(n+1) := by positivity
        linarith⟩
  · have he : {w | ((massFirst (massDifference X Y w) a T) : WithTop ℝ≥0) ≤ ↑r} = univ := by
      ext w
      simp only [mem_setOf_eq,WithTop.coe_le_coe,mem_univ,iff_true]
      exact (massFirst_le _ _ _).trans (le_of_not_gt hr)
    rw [he]; exact MeasurableSet.univ
end Unified.Local16
#print axioms Unified.Local16.massFirst_stop

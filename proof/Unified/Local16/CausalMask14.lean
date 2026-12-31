import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace SHEG14.Causal

abbrev Plane := ℝ × ℝ
abbrev Space := Lp ℝ 2 (volume : Measure Plane)
local instance : MeasurableSpace Space := borel Space
local instance : BorelSpace Space := ⟨rfl⟩
abbrev Reader := Space →L[ℝ] Space
def strip (d : ℝ≥0) : Set Plane := Ioo (0:ℝ) d ×ˢ univ
def Cut (d : ℝ≥0) (w : Plane → ℝ) (A : Reader) :=
  ∀ f : Space, ⇑(A f) =ᵐ[volume] fun z => (strip d).indicator w z * f z
def Admissible (T : ℝ≥0) (w : Plane → ℝ) :=
  ∀ d : ℝ≥0, 0 < d → d < T → ∃ A B, Cut d w A ∧ Cut d (fun _ => 1) B

variable {X : Type*} [m : MeasurableSpace X] {T : ℝ≥0} {w : Plane → ℝ}

def Pair (T : ℝ≥0) (w : Plane → ℝ) (s : ℝ≥0) (p : Prop) (f g : Space) :=
  ∀ᵐ z : Plane ∂volume, z ∈ strip T →
    (z.1 ≤ (s:ℝ) → f z = 0) ∧ (p → g z = w z * f z) ∧ (¬p → g z = 0)

theorem zeroPair (s : ℝ≥0) (p : Prop) : Pair T w s p 0 0 := by
  unfold Pair
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with z h _
  simp [h]

theorem off_line (s : ℝ≥0) : ∀ᵐ z : Plane ∂volume, z.1 ≠ (s:ℝ) := by
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ (s:ℝ) := by
    rw [ae_iff]
    simp
  exact Measure.quasiMeasurePreserving_fst.ae h

abbrev Early (T : ℝ≥0) := {q : ℚ // 0 < (q:ℝ).toNNReal ∧ (q:ℝ).toNNReal < T}
def rad (q : Early T) := (q.val:ℝ).toNNReal

theorem pair_iff {A B : Early T → Reader}
    (ha : ∀ q, Cut (rad q) w (A q)) (hb : ∀ q, Cut (rad q) (fun _ => 1) (B q))
    (s : ℝ≥0) (p : Prop) (f g : Space) :
    Pair T w s p f g ↔ ∀ q : Early T,
      (rad q ≤ s → B q f = 0) ∧ (p → B q g = A q f) ∧ (¬p → B q g = 0) := by
  constructor
  · intro h q
    have hz : ∀ᵐ z : Plane ∂volume, z ∈ strip (rad q) →
        (z.1 ≤ (s:ℝ) → f z = 0) ∧ (p → g z = w z * f z) ∧ (¬p → g z = 0) := by
      filter_upwards [h] with z he hq
      exact he ⟨⟨hq.1.1,hq.1.2.trans (NNReal.coe_lt_coe.mpr q.property.2)⟩,trivial⟩
    refine ⟨fun le => Lp.ext ?_,fun hp => Lp.ext ?_,fun hn => Lp.ext ?_⟩
    · filter_upwards [hb q f,hz,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with z e h1 h0
      by_cases hq : z ∈ strip (rad q)
      · simp [e,hq,h0,(h1 hq).1 (hq.1.2.le.trans (NNReal.coe_le_coe.mpr le))]
      simp [e,hq,h0]
    · filter_upwards [hb q g,ha q f,hz] with z e e' h1
      by_cases hq : z ∈ strip (rad q)
      · simp [e,e',hq,(h1 hq).2.1 hp]
      simp [e,e',hq]
    · filter_upwards [hb q g,hz,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with z e h1 h0
      by_cases hq : z ∈ strip (rad q)
      · simp [e,hq,h0,(h1 hq).2.2 hn]
      simp [e,hq,h0]
  · intro h
    have local_eq (q : Early T) :
        ∀ᵐ z : Plane ∂volume, z ∈ strip (rad q) →
          (rad q ≤ s → f z = 0) ∧ (p → g z = w z * f z) ∧ (¬p → g z = 0) := by
      filter_upwards [hb q g,hb q f,ha q f,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)]
        with z eg ef ea ez hz
      rw [indicator_of_mem hz,one_mul] at eg ef
      rw [indicator_of_mem hz] at ea
      refine ⟨fun he => ?_,fun hp => ?_,fun hn => ?_⟩
      · rw [← ef,(h q).1 he,ez]
        rfl
      · rw [← eg,(h q).2.1 hp,ea]
      · rw [← eg,(h q).2.2 hn,ez]
        rfl
    unfold Pair
    filter_upwards [ae_all_iff.mpr local_eq,off_line s] with z hz hne hT
    have cover (d : ℝ≥0) (hd : z.1 < d) (ht : d ≤ T) :
        ∃ q : Early T, z ∈ strip (rad q) ∧ rad q < d := by
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
      have h0 := hT.1.1.trans hq
      have h1 : (q:ℝ).toNNReal < d := NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ h0.le]; exact hq')
      exact ⟨⟨q,Real.toNNReal_pos.mpr h0,h1.trans_le ht⟩,⟨⟨hT.1.1,by
        change z.1 < ((q:ℝ).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ h0.le]; exact hq⟩,trivial⟩,h1⟩
    obtain ⟨q,hq,hq'⟩ := cover T hT.1.2 le_rfl
    refine ⟨fun hle => ?_,(hz q hq).2⟩
    by_cases ht : s ≤ T
    · obtain ⟨u,hu,hu'⟩ := cover s (lt_of_le_of_ne hle hne) ht
      exact (hz u hu).1 hu'.le
    exact (hz q hq).1 (hq'.le.trans (le_of_not_ge ht))

theorem measurable_pair [SecondCountableTopology Space] (ad : Admissible T w)
    {f g : X → Space} {s : X → ℝ≥0} {E : Set X}
    (hf : Measurable f) (hg : Measurable g) (hs : Measurable s) (hE : MeasurableSet E) :
    MeasurableSet {x | Pair T w (s x) (x ∈ E) (f x) (g x)} := by
  choose A B hA hB using fun q : Early T => ad (rad q) q.property.1 q.property.2
  simp_rw [pair_iff hA hB]
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro q
  have hb := (B q).continuous.measurable.comp hg
  have h1 := measurableSet_eq_fun ((B q).continuous.measurable.comp hf)
    (measurable_const (a:=(0:Space)))
  have h2 := measurableSet_eq_fun hb ((A q).continuous.measurable.comp hf)
  have h3 := measurableSet_eq_fun hb (measurable_const (a:=(0:Space)))
  have h4 : MeasurableSet {x | rad q ≤ s x} := measurableSet_le measurable_const hs
  convert (h4.compl.union h1).inter ((hE.compl.union h2).inter (hE.union h3)) using 1
  ext x
  simp only [mem_ofPred_eq,mem_inter_iff,mem_union,mem_compl_iff,Function.comp_apply,
    imp_iff_not_or,not_not]

def fixAt (T : ℝ≥0) (w : Plane → ℝ) (s : ℝ≥0) (p : Prop)
    (f g u : Space) : Space := by
  classical
  exact if Pair T w s p f g then u else 0

theorem fixAt_meas [SecondCountableTopology Space] (ad : Admissible T w)
    {f g u : X → Space} {s : X → ℝ≥0} {E : Set X}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hs : Measurable s) (hE : MeasurableSet E) :
    Measurable (fun x => fixAt T w (s x) (x ∈ E) (f x) (g x) (u x)) := by
  classical
  exact Measurable.ite (measurable_pair ad hf hg hs hE) hu measurable_const

theorem fixAt_good (T : ℝ≥0) (w : Plane → ℝ) (s : ℝ≥0) (p : Prop) (f g : Space) :
    Pair T w s p (fixAt T w s p f g f) (fixAt T w s p f g g) := by
  unfold fixAt
  split_ifs with h
  · exact h
  exact zeroPair s p

theorem fixAt_eq {s : ℝ≥0} {p : Prop} {f g : Space}
    (h : Pair T w s p f g) (u : Space) : fixAt T w s p f g u = u := by
  unfold fixAt
  exact if_pos h

end SHEG14.Causal

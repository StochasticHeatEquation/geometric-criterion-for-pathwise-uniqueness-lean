import Unified.LinearInputs16.AnalyticDom
import Unified.LinearInputs16.KilledSemigroup

/- Physical rows in source, target order. This does not use a pointwise
   representative of a Radon–Nikodym derivative in the source variable. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Physical27
open Unified.LinearInputs16 Unified.Theory10 SHEUnified.R2

abbrev Point := ℝ × ℝ
abbrev Domain := Option (ℝ × ℝ)

theorem interval_valid {a b : ℝ} (h : a < b) : ValidDomain (some (a,b)) := by
  rintro I hi
  cases Option.some.inj hi
  exact h

def law (a b : ℝ) (s : ℝ≥0) (y : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (analyticKernel (some (a,b)) s y x))

theorem law_eq {a b : ℝ} (h : a < b) {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    law a b s y = (interval a b).trans canonicalWiener ((s:ℝ),y) := by
  simpa only [law,analyticKernel,if_pos (show 0 < (s:ℝ) from hs),Real.toNNReal_coe] using
    analyticDirichlet_row h hs y

/-- Measure-valued Chapman–Kolmogorov for every start, including point sources.
The zero-duration identity on the active interval is separate. -/
theorem law_comp {a b : ℝ} (h : a < b) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (y : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    law a b (s+t) y B = ∫⁻ z, law a b t z B ∂law a b s y := by
  simp_rw [law_eq h (add_pos hs ht),law_eq h ht,law_eq h hs]
  exact canonical_trans_semigroup (interval a b) s t y hB

structure Flow where
  row : Point → Point → ℝ
  joint : Measurable (Function.uncurry row)
  nonneg : ∀ p q, p.1 < q.1 → 0 ≤ row p q
  dom : ∀ p q, p.1 < q.1 → ‖row p q‖ ≤ heatKernel (q.1-p.1) (p.2-q.2)

namespace Flow
def fixed (D : Domain) (hD : ValidDomain D) : Flow where
  row p q := analyticKernel D (q.1-p.1) p.2 q.2
  joint := (analyticKernel_joint D).comp
    (((measurable_snd.fst.sub measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd.snd)
  nonneg := by
    intro p q hp
    cases D with
    | none => exact heatKernel_nonneg _ _
    | some I =>
      have hd := sub_pos.mpr hp
      simp only [analyticKernel,if_pos hd]
      exact analyticDirichlet_nonneg (hD I rfl) (Real.toNNReal_pos.mpr hd) _ _
  dom p q hp := analyticKernel_dom D hD (sub_pos.mpr hp) _ _

variable (K J : Flow)

def across (c : ℝ) (p q : Point) : ℝ :=
  ∫ z, K.row p (c,z) * J.row (c,z) q

theorem across_joint (c : ℝ) : Measurable (Function.uncurry (K.across J c)) := by
  have h : Measurable (fun u : (Point × Point) × ℝ =>
      K.row u.1.1 (c,u.2) * J.row (c,u.2) u.1.2) :=
    (K.joint.comp (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (J.joint.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem across_dom {c : ℝ} {p q : Point} (hp : p.1 < c) (hq : c < q.1) :
    ‖K.across J c p q‖ ≤ heatKernel (q.1-p.1) (p.2-q.2) := by
  unfold across
  refine (norm_integral_le_of_norm_le (f:=fun z => K.row p (c,z) * J.row (c,z) q)
    (integrable_heatKernel_mul_heatKernel (sub_pos.mpr hp) (sub_pos.mpr hq) p.2 q.2)
    (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (K.dom p (c,z) hp) (J.dom (c,z) q hq)
      (norm_nonneg _) (heatKernel_nonneg _ _)
  · rw [integral_heatKernel_mul_heatKernel (sub_pos.mpr hp) (sub_pos.mpr hq),
      show c-p.1+(q.1-c) = q.1-p.1 by ring]

/-- At a cut the old row ends at c. An input inserted at c uses the new row.
For p.1 < c < q.1 the integral is over the full line with zero extensions. -/
def splice (c : ℝ) : Flow where
  row p q := if c ≤ p.1 then J.row p q else
    if q.1 ≤ c then K.row p q else K.across J c p q
  joint := Measurable.ite (measurableSet_le measurable_const measurable_fst.fst) J.joint
    (Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) K.joint
      (K.across_joint J c))
  nonneg := by
    intro p q hpq
    split
    · exact J.nonneg p q hpq
    next hp =>
      split
      · exact K.nonneg p q hpq
      next hq =>
        exact integral_nonneg fun z => mul_nonneg (K.nonneg p (c,z) (lt_of_not_ge hp))
          (J.nonneg (c,z) q (lt_of_not_ge hq))
  dom := by
    intro p q hpq
    split
    · exact J.dom p q hpq
    next hp =>
      split
      · exact K.dom p q hpq
      next hq => exact K.across_dom J (lt_of_not_ge hp) (lt_of_not_ge hq)

theorem splice_cross {p q : Point} {c : ℝ} (hp : p.1 < c) (hq : c < q.1) :
    (K.splice J c).row p q = ∫ z, K.row p (c,z) * J.row (c,z) q := by
  simp only [splice,if_neg hp.not_ge,if_neg hq.not_ge,across]

theorem splice_new {p q : Point} {c : ℝ} (hp : c ≤ p.1) :
    (K.splice J c).row p q = J.row p q := by simp only [splice,if_pos hp]

theorem splice_old {p q : Point} {c : ℝ} (hp : p.1 < c) (hq : q.1 ≤ c) :
    (K.splice J c).row p q = K.row p q := by
  simp only [splice,if_neg hp.not_ge,if_pos hq]

theorem row_integrable {p : Point} {s : ℝ} (h : p.1 < s) :
    Integrable (fun z => K.row p (s,z)) := by
  have hm : Measurable (fun z => K.row p (s,z)) :=
    K.joint.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (integrable_heatKernel_sub (sub_pos.mpr h) p.2).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => K.dom p (s,z) h)

theorem mass_le {p : Point} {s : ℝ} (h : p.1 < s) :
    ‖∫ z, K.row p (s,z)‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (f:=fun z => K.row p (s,z)) (integrable_heatKernel_sub (sub_pos.mpr h) p.2)
    (ae_of_all _ fun z => K.dom p (s,z) h)).trans_eq ?_
  exact integral_heatKernel_sub (sub_pos.mpr h) p.2

end Flow

structure Segment where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
def Segment.domain (D : Segment) : Domain := some (D.lo,D.hi)
def Segment.flow (D : Segment) : Flow := Flow.fixed D.domain (interval_valid D.lt)

/-- The actual list may be any finite increasing sequence of deterministic
times and nested intervals. Neither condition is needed for the upper bounds. -/
def stages (firstSeg : Segment) (steps : List (ℝ≥0 × Segment)) : Flow :=
  steps.foldl (fun K e => K.splice e.2.flow e.1) firstSeg.flow

theorem stages_snoc (firstSeg : Segment) (steps : List (ℝ≥0 × Segment))
    (c : ℝ≥0) (D : Segment) :
    stages firstSeg (steps ++ [(c,D)]) = (stages firstSeg steps).splice D.flow c := by
  simp only [stages,List.foldl_append,List.foldl_cons,List.foldl_nil]

end Unified.Physical27

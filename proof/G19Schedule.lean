import G19KilledRules
import Unified.LinearInputs16.KilledCanonical
import Unified.ConvKernel

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Unified.Theory10 Unified.LinearInputs16

noncomputable section
namespace SHEUnified.Group19.Killed

/-- The row is oriented from the point q to p. The endpoint convention
at an enlargement r uses the old window for incoming mass and the new
window for outgoing mass. No time is rounded to a grid. -/
structure Row where
  val : Plane → Plane → ℝ
  meas : Measurable (Function.uncurry val)
  nonneg : ∀ q p, 0 ≤ val q p
  upper : ∀ q p, val q p ≤ if q.1 < p.1 then
      heatKernel (p.1-q.1) (q.2-p.2) else 0

namespace Row

def single (V : Window) : Row where
  val q p := (canonicalRows V).kernel (p.1,q.2) (q.1,p.2)
  meas := (canonicalRows V).meas.comp
    ((measurable_snd.fst.prodMk measurable_fst.snd).prodMk
      (measurable_fst.fst.prodMk measurable_snd.snd))
  nonneg := by
    intro q p
    by_cases h : q.1 < p.1
    · simpa [canonicalRows,pathRows,killedRows,h] using
        V.density_nonneg canonicalWiener (p.1-q.1,q.2) p.2
    · simp [canonicalRows,pathRows,killedRows,h]
  upper := by
    intro q p
    by_cases h : q.1 < p.1
    · simpa [canonicalRows,pathRows,killedRows,h] using
        V.density_le canonicalWiener (p.1-q.1,q.2) p.2
    · simp [canonicalRows,pathRows,killedRows,h]

theorem single_test (V : Window) (s u : ℝ≥0) (h : s < u) (y : ℝ) (f : ℝ → ℝ) :
    (∫ z, (single V).val (s,y) (u,z) * f z) = V.test canonicalWiener u f (s,y) := by
  rw [V.test_density canonicalWiener canonicalWiener_brownian
    (p := (s,y)) (S := u) h f]
  simp [single,canonicalRows,pathRows,killedRows,Window.lag,NNReal.coe_lt_coe.mpr h]

theorem upper_pos (A : Row) {q p : Plane} (h : q.1 < p.1) :
    A.val q p ≤ heatKernel (p.1-q.1) (q.2-p.2) := by
  simpa only [if_pos h] using A.upper q p

theorem late (A : Row) {q p : Plane} (h : ¬q.1 < p.1) :
    A.val q p = 0 := by
  apply le_antisymm _ (A.nonneg _ _)
  simpa only [if_neg h] using A.upper q p

def cross (r : ℝ) (A B : Row) (q p : Plane) :=
  ∫ z : ℝ, A.val q (r,z) * B.val (r,z) p

theorem cross_meas (r : ℝ) (A B : Row) :
    Measurable (Function.uncurry (cross r A B)) := by
  have hm : Measurable (fun x : (Plane × Plane) × ℝ =>
      A.val x.1.1 (r,x.2) * B.val (r,x.2) x.1.2) :=
    (A.meas.comp (measurable_fst.fst.prodMk
      (measurable_const.prodMk measurable_snd))).mul
    (B.meas.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst.snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem cross_le {r : ℝ} (A B : Row) {q p : Plane} (h : q.1 < r) (k : r < p.1) :
    cross r A B q p ≤ heatKernel (p.1-q.1) (q.2-p.2) := by
  have hi := integrable_heatKernel_mul_heatKernel (sub_pos.mpr h) (sub_pos.mpr k) q.2 p.2
  have hm : Measurable (fun z : ℝ => A.val q (r,z) * B.val (r,z) p) :=
    (A.meas.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).mul
    (B.meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hu (z : ℝ) : A.val q (r,z) * B.val (r,z) p ≤
      heatKernel (r-q.1) (q.2-z) * heatKernel (p.1-r) (z-p.2) :=
    mul_le_mul (A.upper_pos (q:=q) (p:=(r,z)) h)
      (B.upper_pos (q:=(r,z)) (p:=p) k) (B.nonneg _ _) (heatKernel_nonneg _ _)
  have hh : Integrable (fun z : ℝ => A.val q (r,z) * B.val (r,z) p) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (A.nonneg _ _) (B.nonneg _ _))]
      exact hu z)
  unfold cross
  refine (integral_mono hh hi hu).trans_eq ?_
  rw [integral_heatKernel_mul_heatKernel (sub_pos.mpr h) (sub_pos.mpr k),
      show r-q.1+(p.1-r) = p.1-q.1 by ring]

def join (r : ℝ) (A B : Row) : Row where
  val q p := if q.1 < r then
    (if r < p.1 then cross r A B q p else A.val q p) else B.val q p
  meas := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_const)
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
      (cross_meas r A B) A.meas) B.meas
  nonneg := by
    intro q p
    split
    · split
      · exact integral_nonneg fun z => mul_nonneg (A.nonneg _ _) (B.nonneg _ _)
      · exact A.nonneg _ _
    · exact B.nonneg _ _
  upper := by
    intro q p
    by_cases h : q.1 < r
    · rw [if_pos h]
      by_cases k : r < p.1
      · rw [if_pos k,if_pos (h.trans k)]
        exact cross_le A B h k
      · rw [if_neg k]
        exact A.upper q p
    · rw [if_neg h]
      exact B.upper q p

theorem cross_test (V : Window) (B : Row) (s r : ℝ≥0) (h : s < r)
    (y : ℝ) (p : Plane) (k : (r:ℝ) < p.1) :
    (join r (single V) B).val (s,y) p =
      V.test canonicalWiener r (fun z => B.val (r,z) p) (s,y) := by
  simp only [join,if_pos (NNReal.coe_lt_coe.mpr h),if_pos k]
  exact single_test V s r h y _

end Row

structure Interval where
  left : ℝ
  right : ℝ
  proper : left < right

def Interval.win (D : Interval) : Window := Unified.Theory10.interval D.left D.right

/-- A finite, possibly empty list of future enlargements. -/
inductive Plan where
  | last (D : Interval)
  | step (D : Interval) (r : ℝ≥0) (rest : Plan)

namespace Plan

def first : Plan → Interval
  | .last D => D
  | .step D _ _ => D

def legal : ℝ≥0 → ℝ≥0 → Plan → Prop
  | t, T, .last _ => t ≤ T
  | t, T, .step D r tail => t ≤ r ∧ r ≤ T ∧ D.win.V ⊆ tail.first.win.V ∧ legal r T tail

def row : Plan → Row
  | .last D => Row.single D.win
  | .step D r tail => Row.join r (Row.single D.win) tail.row

def atTime (s : ℝ≥0) : Plan → Interval
  | .last D => D
  | .step D r tail => if s < r then D else atTime s tail

theorem step_restart (D : Interval) (r : ℝ≥0) (tail : Plan) (s : ℝ≥0)
    (hs : s < r) (y : ℝ) (p : Plane) (hp : (r:ℝ) < p.1) :
    (step D r tail).row.val (s,y) p =
      D.win.test canonicalWiener r (fun z => tail.row.val (r,z) p) (s,y) :=
  Row.cross_test D.win tail.row s r hs y p hp

theorem step_in (D : Interval) (r : ℝ≥0) (tail : Plan) (q p : Plane)
    (hs : q.1 < (r:ℝ)) (hp : p.1 ≤ (r:ℝ)) :
    (step D r tail).row.val q p = (Row.single D.win).val q p := by
  simp [row,Row.join,hs,not_lt.mpr hp]

theorem step_out (D : Interval) (r : ℝ≥0) (tail : Plan) (q p : Plane)
    (hs : (r:ℝ) ≤ q.1) :
    (step D r tail).row.val q p = tail.row.val q p := by
  simp [row,Row.join,not_lt.mpr hs]

end Plan
end SHEUnified.Group19.Killed
end

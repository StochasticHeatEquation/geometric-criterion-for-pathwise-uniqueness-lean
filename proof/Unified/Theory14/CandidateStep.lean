import Unified.Theory14.CandidateList
import Unified.Theory14.StoppedBridge

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

abbrev Profile := ℤ → ℝ
abbrev Memory := ℝ≥0 × Profile

def Nonneg (D : Finset ℤ) (x : Profile) := ∀ i ∈ D, 0 ≤ x i

/-- Data needed for interlacing on each time gap. No stochastic path is supplied. -/
structure Drift {D : Finset ℤ} (L : Model D) where
  move : ℝ≥0 → Profile → Profile
  meas : Measurable (Function.uncurry move)
  zero : ∀ x, Nonneg D x → move 0 x = x
  pos : ∀ t x, Nonneg D x → Nonneg D (move t x)
  contract : ∀ t x, Nonneg D x → mass L (move t x) ≤ mass L x

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

def evolve (a : Memory) (t : ℝ≥0) := G.move (t - a.1) a.2

def accept (L : Model D) (x : Profile) (p : Tag) : Prop :=
  p.1 ∈ D ∧ L.ε ≤ p.2.2.1 ∧ 0 < p.2.2.2 ∧
    p.2.2.2 ≤ L.l * L.e p.1 * (x p.1) ^ L.α

def addMark (L : Model D) (x : Profile) (p : Tag) : Profile :=
  fun i => x i + if p.1 = i then p.2.2.1 / L.l else 0

open Classical in
/-- The memory holds the time and post-state of the last accepted jump.
Rejections leave it untouched. The test against R uses the old mass. -/
def step (a : Memory) (p : Tag) : Memory :=
  if mass L a.2 < R ∧ accept L (evolve G a p.2.1) p then
    (p.2.1,addMark L (evolve G a p.2.1) p) else a

def run (a : Memory) (w : List Tag) : Memory := w.foldl (step G R) a

def value (t : ℝ≥0) (a : Memory) : Profile :=
  if mass L a.2 < R then evolve G a t else a.2

def alarm (L : Model D) (R : ℝ) (a : Memory) : WithTop ℝ≥0 :=
  if mass L a.2 < R then ⊤ else ↑a.1

theorem mass_meas (L : Model D) : Measurable (mass L) :=
  measurable_const.mul (Finset.measurable_fun_sum D (fun i _ => measurable_pi_apply i))

theorem evolve_meas : Measurable (Function.uncurry (evolve G)) :=
  G.meas.comp ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd)

theorem accept_meas (L : Model D) : MeasurableSet {z : Profile × Tag | accept L z.1 z.2} := by
  have hv : Measurable (fun z : Profile × Tag => z.1 z.2.1) :=
    (show Measurable (fun v : ℤ × Profile => v.2 v.1) from
      measurable_from_prod_countable_right fun i => measurable_pi_apply i).comp
      (measurable_snd.fst.prodMk measurable_fst)
  have he : Measurable (fun z : Profile × Tag => L.e z.2.1) :=
    Measurable.of_discrete.comp measurable_snd.fst
  exact ((show Measurable (fun z : Profile × Tag => z.2.1) from measurable_snd.fst) D.finite_toSet.measurableSet).inter
    ((measurableSet_le (measurable_const (a := L.ε)) measurable_snd.snd.snd.fst).inter
      ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd.snd.snd.snd).inter
        (measurableSet_le measurable_snd.snd.snd.snd
          (((measurable_const (a := L.l)).mul he).mul (hv.pow_const L.α)))))

theorem addMark_meas (L : Model D) : Measurable (Function.uncurry (addMark L)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    (Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
      (measurable_snd.snd.snd.fst.div_const L.l) measurable_const)

theorem step_meas : Measurable (Function.uncurry (step G R)) := by
  classical
  have hv : Measurable (fun z : Memory × Tag => (evolve G z.1 z.2.2.1,z.2)) :=
    ((evolve_meas G).comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd
  exact Measurable.ite ((measurableSet_lt ((mass_meas L).comp measurable_fst.snd)
    measurable_const).inter (hv (accept_meas L)))
    (measurable_snd.snd.fst.prodMk ((addMark_meas L).comp hv)) measurable_fst

theorem run_meas (a : Memory) : Measurable (run G R a) := by
  apply measurable_list
  intro n
  induction n with
  | zero => simp only [List.ofFn_zero,run,List.foldl_nil]; exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun v : Fin (n+1) → Tag => fun i : Fin n => v i.castSucc) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
    have hl : Measurable (fun v : Fin (n+1) → Tag => v (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    simp only [List.ofFn_succ',List.concat_eq_append,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (step_meas G R).comp ((ih.comp hm).prodMk hl)

theorem value_meas (t : ℝ≥0) : Measurable (value G R t) :=
  Measurable.ite (measurableSet_lt ((mass_meas L).comp measurable_snd) measurable_const)
    ((evolve_meas G).comp (measurable_id.prodMk measurable_const)) measurable_snd

end Unified.Theory14.Candidates

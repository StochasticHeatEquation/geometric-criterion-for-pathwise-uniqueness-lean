import Unified.Theory14.Interlace
import Mathlib.Data.Finset.Sort

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

/-- The site is tagged separately. The remaining coordinates are time,
jump mass z, and threshold a, in the order used by Theory13. -/
abbrev Mark (D : Finset ℤ) := ↥D × ℝ≥0 × ℝ × ℝ
abbrev Vec (D : Finset ℤ) := State D.card

structure Model (D : Finset ℤ) where
  l : ℝ
  ε : ℝ
  α : ℝ
  hl : 0 < l
  hε : 0 < ε
  hα : 1 < α
  e : ℤ → ℝ
  binary : ∀ i ∈ D, e i = 0 ∨ e i = 1
  κ : Measure ℝ
  moment : Integrable (fun z => z) (κ.restrict (Ici ε))

variable {D : Finset ℤ} (L : Model D)

def site (i : ↥D) : Fin D.card := (D.orderIsoOfFin rfl).symm i
def time (p : Mark D) : ℝ := p.2.1
def rate (i : ↥D) (x : Vec D) : ℝ :=
  L.l * L.e i * (x (site i) : ℝ) ^ L.α

def accepts (p : Mark D) (x : Vec D) : Prop :=
  L.ε ≤ p.2.2.1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 ≤ rate L p.1 x

theorem indicator_nonneg (i : ↥D) : 0 ≤ L.e i := by
  rcases L.binary i i.property with h | h <;> simp [h]

theorem rate_mono (i : ↥D) : Monotone (rate L i) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (x (site i)).coe_nonneg (NNReal.coe_le_coe.mpr (h _))
      (zero_le_one.trans L.hα.le)) (mul_nonneg L.hl.le (indicator_nonneg L i))

theorem accepts_mono (p : Mark D) : Monotone (accepts L p) :=
  fun _ _ h hx => ⟨hx.1,hx.2.1,hx.2.2.trans (rate_mono L _ h)⟩

def jump (p : Mark D) : Vec D :=
  fun j => if site p.1 = j then (p.2.2.1 / L.l).toNNReal else 0

def scheme : Scheme D.card (Mark D) :=
  Scheme.additive (accepts L) (accepts_mono L) (jump L)

theorem update_at {x : Vec D} {p : Mark D} (ha : accepts L p x) (i : ↥D) :
    ((scheme L).update p x (site i) : ℝ) =
      (x (site i) : ℝ) + if p.1 = i then p.2.2.1 / L.l else 0 := by
  have hz := div_nonneg (L.hε.le.trans ha.1) L.hl.le
  change ((x (site i) + jump L p (site i) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_add]
  by_cases h : p.1 = i <;> simp [jump,site,Real.coe_toNNReal _ hz,h]

theorem common_order {x y : Vec D} (h : x ≤ y) (p : Mark D) :
    (scheme L).update p x ≤ (scheme L).update p y :=
  fun j => add_le_add (h j) le_rfl

theorem measurable_rate : Measurable fun u : ↥D × Vec D => rate L u.1 u.2 := by
  apply measurable_from_prod_countable_right
  intro i
  change Measurable (rate L i)
  unfold rate
  fun_prop

theorem measurable_accepts :
    MeasurableSet {q : Mark D × Vec D | accepts L q.1 q.2} := by
  have hz : Measurable fun q : Mark D × Vec D => q.1.2.2.1 := measurable_fst.snd.snd.fst
  have ha : Measurable fun q : Mark D × Vec D => q.1.2.2.2 := measurable_fst.snd.snd.snd
  exact (measurableSet_le (measurable_const (a := L.ε)) hz).inter
    ((measurableSet_lt (measurable_const (a := (0 : ℝ))) ha).inter
      (measurableSet_le ha
        ((measurable_rate L).comp (measurable_fst.fst.prodMk measurable_snd))))

theorem measurable_jump : Measurable (jump L) := by
  apply measurable_pi_iff.mpr
  intro j
  exact Measurable.ite (measurableSet_eq_fun
    ((measurable_of_countable site).comp measurable_fst) measurable_const)
    (measurable_snd.snd.fst.div_const L.l).real_toNNReal measurable_const

theorem measurable_update :
    Measurable fun q : Mark D × Vec D => (scheme L).update q.1 q.2 :=
  measurable_snd.add ((measurable_jump L).comp measurable_fst)

theorem measurable_step :
    Measurable fun q : Mark D × Vec D => (scheme L).step q.1 q.2 :=
  Measurable.ite (measurable_accepts L) (measurable_update L) measurable_snd

end Unified.Theory14.Dual

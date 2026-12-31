import SHEUnified.R3.LayerFamily
import SHEUnified.R3.CrossOrder
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {N : ℤ → Ω → Measure Raw} {f : ℤ → ℝ}

/-- Use only the current values, even off the simultaneous full event.
This construction does not test success at a future time. -/
def readField (D : Finset ℤ) (X : ℕ → ℝ≥0 × Ω → ℤ → ℝ)
    (p : ℝ≥0 × Ω) (i : ℤ) : ℝ :=
  if i ∈ D then max 0 (limUnder atTop fun n => X n p i) else 0

theorem readField_measurable {B : Type} [mb : MeasurableSpace B]
    {X : ℕ → ℝ≥0 × Ω → ℤ → ℝ} (p : B → ℝ≥0 × Ω)
    (hm : ∀ n, ∀ i ∈ D, Measurable (fun b => X n (p b) i)) :
    Measurable (fun b => readField D X (p b)) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ D
  · have hl : StronglyMeasurable (fun b => limUnder atTop fun n => X n (p b) i) :=
      StronglyMeasurable.limUnder (f := fun n b => X n (p b) i)
        (fun n => (hm n i hi).stronglyMeasurable)
    simp only [readField,ite_eq_left hi]
    exact measurable_const.max hl.measurable
  · simp only [readField,ite_eq_right hi]
    exact measurable_const

theorem readField_value {X : ℕ → ℝ≥0 × Ω → ℤ → ℝ} {p : ℝ≥0 × Ω} {i : ℤ} {x : ℝ}
    (hi : i ∈ D) (hx : 0 ≤ x) (he : ∀ᶠ n in atTop, X n p i = x) :
    readField D X p i = x := by
  have ht : Tendsto (fun n => X n p i) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  rw [readField,ite_eq_left hi,ht.limUnder_eq,max_eq_right hx]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

def diagonalPost (A : LayerFamily L P F N f) (k : ℕ → ℕ) :=
  readField D (fun n : ℕ => A.X n (k n))

def diagonalPre (A : LayerFamily L P F N f) (k : ℕ → ℕ) :=
  readField D (fun n : ℕ => Unified.Theory13.live (A.τ n (k n)) (A.U n (k n)))

theorem diagonal_observed (A : LayerFamily L P F N f) (k : ℕ → ℕ) :
    (∀ t : ℝ≥0, Measurable[F t] (fun ω => diagonalPost A k (t,ω))) ∧
    Measurable[F.predictable] (diagonalPre A k) := by
  constructor
  · intro t
    exact readField_measurable (mb := F t) (X := fun n : ℕ => A.X n (k n))
      (fun ω => (t,ω)) (fun n => (A.chain n (k n)).adapted t)
  · apply readField_measurable (mb := F.predictable)
      (X := fun n : ℕ => Unified.Theory13.live (A.τ n (k n)) (A.U n (k n))) id
    intro n i hi
    have C := A.chain n (k n)
    simp only [id_eq,Unified.Theory13.live,ite_apply,Pi.zero_apply]
    exact Unified.Theory13.stopped_left (x := fun p => A.X n (k n) p i)
      (u := fun p => A.U n (k n) p i) C.stop (fun s => C.adapted s i hi)
      (fun ω s hs ht => C.left ω s hs ht i hi)

theorem diagonal_nonnegative (A : LayerFamily L P F N f) (k : ℕ → ℕ)
    (p : ℝ≥0 × Ω) (i : ℤ) : 0 ≤ diagonalPost A k p i ∧ 0 ≤ diagonalPre A k p i := by
  simp only [diagonalPost,diagonalPre,readField]
  split
  · exact ⟨le_max_left _ _,le_max_left _ _⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem diagonal_outside (A : LayerFamily L P F N f) (k : ℕ → ℕ)
    (p : ℝ≥0 × Ω) {i : ℤ} (hi : i ∉ D) :
    diagonalPost A k p i = 0 ∧ diagonalPre A k p i = 0 := by
  simp [diagonalPost,diagonalPre,readField,hi]

/-- One path event identifies this single adapted and predictable pair
with every successful computation, including ones off the diagonal. -/
theorem diagonal_matches {A : LayerFamily L P F N f} {k : ℕ → ℕ}
    {T : ℝ≥0} {j : ℕ} {ω : Ω} (simple : InjOn time (points D (positive N) ω))
    (pieces : ∀ᶠ n : ℕ in atTop, Piece A n (k n) ω) (ok : Piece A T j ω) :
    (∀ r ≤ T, ∀ i ∈ D, diagonalPost A k (r,ω) i = A.X T j (r,ω) i) ∧
      (∀ r ∈ Ioc 0 T, ∀ i ∈ D, diagonalPre A k (r,ω) i = A.U T j (r,ω) i) := by
  obtain ⟨b,hb⟩ := exists_nat_ge T
  have later : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ≥0) :=
    (eventually_ge_atTop b).mono fun _ hn => hb.trans (Nat.cast_le.mpr hn)
  constructor
  · intro r hr i hi
    unfold diagonalPost
    apply readField_value hi (ok.path.pos r hr i hi)
    filter_upwards [pieces,later] with n hn ht
    exact ((trace_agreement ok.path hn.path simple).1 r hr (hr.trans ht) i hi).symm
  · intro r hr i hi
    have pos (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < A.τ T j ω) :=
      ((A.chain T j).before ω s hs).1
    unfold diagonalPre
    apply readField_value hi (pre_positive ok.safe pos ((A.chain T j).left ω) r hr i hi)
    filter_upwards [pieces,later] with n hn ht
    have le := hr.2.trans ht
    have hle := (WithTop.coe_le_coe.mpr le).trans hn.safe.le
    simp only [Unified.Theory13.live,ite_eq_left (And.intro hr.1 hle)]
    exact ((trace_agreement ok.path hn.path simple).2 r hr le i hi).symm

end SHEUnified.R3

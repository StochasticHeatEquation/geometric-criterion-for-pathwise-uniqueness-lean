import SHEUnified.R3.SquareGap
import SHEUnified.R3.SquareAtoms

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω} {R : ℝ} {f : Profile}

def squareAccount (L : Model D) (T : ℝ≥0) (U : ℝ≥0 × Ω → Profile) (ω : Ω) :=
  ∫ s, discount L s * squareCharge L (U (s,ω)) ∂dt T

/-- Pathwise inequality on the entire stopped horizon. Both sums run
over the exact arrivals, including any jump at the terminal time. -/
theorem square_path (hα : L.α = 2)
    (hκ : Integrable (fun z : ℝ => z ^ 2) (L.κ.restrict (Ioi 0)))
    (hf : Nonneg D f) (h : Good L T (positive N) ω) {A : ℤ → Finset Raw}
    (ha : MassAtoms L N (stop (Killed.drift L) R T N f)
      (pre (Killed.drift L) R T N f) ω A) :
    let G := Killed.drift L
    let U := Unified.Theory13.live (stop G R T N f) (pre G R T N f)
    discount L T * mass L (post G R T N f (T,ω)) ^ 2 ≤
      mass L f ^ 2 + (∑ i ∈ D, ∑ p ∈ A i, atomSquare L U ω p) - squareAccount L T U ω := by
  let G := Killed.drift L
  let U := Unified.Theory13.live (stop G R T N f) (pre G R T N f)
  let g := atomSquare L U ω
  let w := records L T N R ω
  let X := post G R T N f
  let Y (s : ℝ≥0) := discount L s * mass L (X (s,ω)) ^ 2 - atomsTo D A g s
  let B := squareGapCharge L R f w
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  have cover (i) (hi : i ∈ D) (p) (hp : p ∈ A i) : (i,p) ∈ w :=
    (arrival_update G R hf h ((ha i hi p).mp hp)).1
  have ht (i) (hi : i ∈ D) (p) (hp : p ∈ A i) : p.1 ∈ Ioc 0 T :=
    ((h.full_mem R _).mp (cover i hi p hp)).2.1
  have segment : SquareStep B 0 T (Y 0) (Y T) := by
    refine Killed.subdivide (w := w) (P := fun s t => SquareStep B s t (Y s) (Y t))
      (fun s => by simp [SquareStep]) ?_ (fun _ _ _ _ _ => square_join) zero_le
    intro s t hst hb
    have hs : SquareStep B s t (discount L s * mass L (X (s,ω)) ^ 2)
        (discount L t * mass L (pre G R T N f (t,ω)) ^ 2) :=
      square_gap L R f w hα hκ hw hst hb
    have hj : discount L t * mass L (X (t,ω)) ^ 2 =
        discount L t * mass L (pre G R T N f (t,ω)) ^ 2 + atomsAt D A g t :=
      square_atom_update hf h ha t (lt_of_le_of_lt zero_le hst)
    refine ⟨hs.1,?_⟩
    unfold Y
    rw [hj,atoms_increment cover g hst hb]
    linarith only [hs.2]
  have hzero : atomsTo D A g 0 = 0 := Finset.sum_eq_zero fun i hi =>
    Finset.sum_eq_zero fun p hp => ite_eq_right (ht i hi p hp).1.not_ge
  have hend : atomsTo D A g T = ∑ i ∈ D, ∑ p ∈ A i, g p :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun p hp =>
      ite_eq_left (ht i hi p hp).2
  have acc : squareAccount L T U ω = ∫ r in ((0 : ℝ≥0) : ℝ)..(T : ℝ), B r :=
    Killed.clock_integral (fun s => discount L s * squareCharge L (U (s,ω))) T
  have ini : X (0,ω) = f := post_initial G R hf T N ω
  have hdisc : discount L 0 = 1 := by simp [discount]
  have hbound := segment.2
  unfold Y at hbound
  rw [hend,hzero,ini,← acc,NNReal.coe_zero,hdisc] at hbound
  change discount L T * mass L (X (T,ω)) ^ 2 ≤
    mass L f ^ 2 + (∑ i ∈ D, ∑ p ∈ A i, g p) - squareAccount L T U ω
  linarith only [hbound]

end SHEUnified.R3

import SHEUnified.R3.SquareRates
import Unified.Theory14.KilledBalance

open MeasureTheory Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D}
    {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω} {R : ℝ} {f : Profile}

def MassAtoms (L : Model D) (N : ℤ → Ω → Measure Raw) (τ : Ω → WithTop ℝ≥0)
    (U : ℝ≥0 × Ω → Profile) (ω : Ω) (A : ℤ → Finset Raw) : Prop :=
  ∀ i ∈ D, ∀ p, p ∈ A i ↔ (i,p) ∈ arrivals L N τ U ω

def atomSquare (L : Model D) (U : ℝ≥0 × Ω → Profile) (ω : Ω) (p : Raw) : ℝ :=
  discount L p.1 * (2 * mass L (U (p.1,ω)) * p.2.1 + p.2.1 ^ 2)

def atomsAt (D : Finset ℤ) (A : ℤ → Finset Raw) (g : Raw → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ i ∈ D, ∑ p ∈ A i, if p.1 = t then g p else 0

def atomsTo (D : Finset ℤ) (A : ℤ → Finset Raw) (g : Raw → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ i ∈ D, ∑ p ∈ A i, if p.1 ≤ t then g p else 0

variable {A : ℤ → Finset Raw} {w : List Tag}

theorem sum_at_unique (hw : Ordered w) (ha : ∀ i ∈ D, ∀ p ∈ A i, (i,p) ∈ w)
    (g : Raw → ℝ) {i : ℤ} (hi : i ∈ D) {p : Raw} (hp : p ∈ A i) :
    atomsAt D A g p.1 = g p := by
  have hu (j) (hj : j ∈ D) (q) (hq : q ∈ A j) (he : q.1 = p.1) :
      (j,q) = (i,p) := Killed.unique_time hw (ha j hj q hq) (ha i hi p hp) he
  unfold atomsAt
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [Finset.sum_eq_single_of_mem p hp,ite_eq_left rfl]
    exact fun q hq hn => ite_eq_right fun he => hn (congrArg Prod.snd (hu i hi q hq he))
  · intro j hj hn
    exact Finset.sum_eq_zero fun q hq => ite_eq_right fun he =>
      hn (congrArg Prod.fst (hu j hj q hq he))

theorem atoms_increment (ha : ∀ i ∈ D, ∀ p ∈ A i, (i,p) ∈ w)
    (g : Raw → ℝ) {s t : ℝ≥0} (hst : s < t) (h : Killed.Between w s t) :
    atomsTo D A g t = atomsTo D A g s + atomsAt D A g t := by
  rw [atomsTo,atomsTo,atomsAt,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases lt_trichotomy p.1 t with hl | he | hg
  · have hs : p.1 ≤ s := le_of_not_gt fun hu => h _ (ha i hi p hp) ⟨hu,hl⟩
    simp [hs,hl.le,hl.ne]
  · simp [he,hst.not_ge]
  · simp [hg.not_ge,hg.ne',(hst.trans hg).not_ge]

theorem live_arrival {τ : Ω → WithTop ℝ≥0} {U : ℝ≥0 × Ω → Profile} {a : Tag}
    (h : a ∈ arrivals L N τ U ω) :
    Unified.Theory13.live τ U (a.2.1,ω) = U (a.2.1,ω) := by
  obtain ⟨_,_,ha,hq⟩ := h
  have hu : 0 < a.2.1 ∧ (a.2.1 : WithTop ℝ≥0) ≤ τ ω := by
    by_contra bad
    rw [ite_eq_right bad,Pi.zero_apply,Real.zero_rpow (zero_lt_one.trans L.hα).ne',mul_zero] at hq
    exact ha.not_ge hq
  exact ite_eq_left hu

/-- All accepted points of the layer, including any overshoot, have
the exact square gain computed at their own predictable left limit. -/
theorem square_atom_update (hf : Nonneg D f) (h : Good L T (positive N) ω)
    (ha : MassAtoms L N (stop (Killed.drift L) R T N f)
      (pre (Killed.drift L) R T N f) ω A) (t : ℝ≥0) (ht : 0 < t) :
    let G := Killed.drift L
    let τ := stop G R T N f
    let U := pre G R T N f
    discount L t * mass L (post G R T N f (t,ω)) ^ 2 =
      discount L t * mass L (U (t,ω)) ^ 2 +
        atomsAt D A (atomSquare L (Unified.Theory13.live τ U) ω) t := by
  let G := Killed.drift L
  let w := records L T N R ω
  let τ := stop G R T N f
  let U := pre G R T N f
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  have cover (i) (hi : i ∈ D) (p) (hp : p ∈ A i) : (i,p) ∈ w :=
    (arrival_update G R hf h ((ha i hi p).mp hp)).1
  change discount L t * mass L (post G R T N f (t,ω)) ^ 2 =
    discount L t * mass L (U (t,ω)) ^ 2 +
      atomsAt D A (atomSquare L (Unified.Theory13.live τ U) ω) t
  by_cases hit : ∃ i ∈ D, ∃ p ∈ A i, p.1 = t
  · obtain ⟨i,hi,p,hp,rfl⟩ := hit
    have harr := (ha i hi p).mp hp
    have hpost : post G R T N f (p.1,ω) = addMark L (U (p.1,ω)) (i,p) :=
      (arrival_update G R hf h harr).2
    have hm : mass L (addMark L (U (p.1,ω)) (i,p)) = mass L (U (p.1,ω)) + p.2.1 :=
      Unified.Theory13.jump_mass (v := U (p.1,ω)) L.hl hi p.2.1
    have he : Unified.Theory13.live τ U (p.1,ω) = U (p.1,ω) := live_arrival harr
    rw [hpost,hm,sum_at_unique hw cover _ hi hp,atomSquare,he]
    ring
  · have miss (i) (hi : i ∈ D) (p) (hp : p ∈ A i) : p.1 ≠ t :=
      fun he => hit ⟨i,hi,p,hp,he⟩
    have he (i) (hi : i ∈ D) : post G R T N f (t,ω) i = U (t,ω) i := by
      have hi' := Killed.delta L R hf h (ha i hi) t ht
      rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (miss i hi p hp)),add_zero] at hi'
      exact hi'
    have hm : mass L (post G R T N f (t,ω)) = mass L (U (t,ω)) :=
      congrArg (L.l * ·) (Finset.sum_congr rfl he)
    have hz (g : Raw → ℝ) : atomsAt D A g t = 0 :=
      Finset.sum_eq_zero fun i hi =>
        Finset.sum_eq_zero fun p hp => ite_eq_right (miss i hi p hp)
    rw [hm,hz,add_zero]

end SHEUnified.R3

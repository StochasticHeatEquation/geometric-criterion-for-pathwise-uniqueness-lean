import Unified.Theory14.KilledJump
import Unified.Theory14.KilledClock

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

open Unified.Theory14.Source Unified.Theory14.Source.Lift
variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω}
variable (R : ℝ) {f : Profile}

theorem actual_layer [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [P.IsComplete] {Y : Ω → Space D}
    (hy : MeasurePreserving Y P (law D (fullIntensity L T))) (hf : Nonneg D f) :
    Layer L P (usual P (recorded hy.measurable)) T (driver Y) R f
      (stop (drift L) R T (driver Y) f) (post (drift L) R T (driver Y) f)
      (pre (drift L) R T (driver Y) f) :=
  Candidates.source_layer (drift L) R hy (fun x _ => move_cont L x) hf

theorem jump_increment {w : List Tag} {i : ℤ} {A : Finset Raw}
    (ha : ∀ p ∈ A, (i,p) ∈ w) {s t : ℝ≥0} (hst : s < t) (h : Between w s t) :
    jumps L A t = jumps L A s + ∑ p ∈ A, if p.1 = t then p.2.1 / L.l else 0 := by
  rw [jumps,jumps,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases lt_trichotomy p.1 t with hl | he | hg
  · have hs : p.1 ≤ s := le_of_not_gt fun hu => h _ (ha p hp) ⟨hu,hl⟩
    simp [hs,hl.le,hl.ne]
  · simp [he,hst.not_ge]
  · simp [hg.not_ge,hg.ne',(hst.trans hg).not_ge]

theorem accumulated (hf : Nonneg D f) (h : Good L T (positive N) ω)
    (i : ℤ) (hi : i ∈ D) {A : Finset Raw}
    (ha : ∀ p, p ∈ A ↔ (i,p) ∈ arrivals L N (stop (drift L) R T N f) (pre (drift L) R T N f) ω) :
    post (drift L) R T N f (T,ω) i =
      f i + (∫ r in (0 : ℝ)..(T : ℝ), speed L R f (records L T N R ω) i r) +
        ∑ p ∈ A, p.2.1 / L.l := by
  let G := drift L
  let w := records L T N R ω
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  have hm (p : Raw) (hp : p ∈ A) : (i,p) ∈ w :=
    (arrival_update G R hf h ((ha _).mp hp)).1
  have ht (p : Raw) (hp : p ∈ A) : p.1 ∈ Ioc 0 T := ((h.full_mem R _).mp (hm _ hp)).2.1
  let y (s : ℝ≥0) := post G R T N f (s,ω) i - jumps L A s
  have hh : Increment (speed L R f w i) 0 T (y 0) (y T) := by
    refine subdivide (w := w) (P := fun s t => Increment (speed L R f w i) s t (y s) (y t))
      (fun s => by simp [Increment]) ?_ (fun _ _ _ _ _ => Increment.join) zero_le
    intro s t hst hb
    obtain ⟨hint,he⟩ := gap L R f w hw hst hb i hi
    refine ⟨hint,?_⟩
    change pre G R T N f (t,ω) i = post G R T N f (s,ω) i + _ at he
    dsimp only [y,G]
    rw [delta L R hf h ha t (lt_of_le_of_lt zero_le hst),jump_increment L hm hst hb,he]
    ring
  have h0 : jumps L A 0 = 0 := Finset.sum_eq_zero fun p hp => ite_eq_right (ht p hp).1.not_ge
  have he : jumps L A T = ∑ p ∈ A, p.2.1 / L.l :=
    Finset.sum_congr rfl fun p hp => ite_eq_left (ht p hp).2
  have hy := hh.2
  dsimp only [y] at hy
  rw [he,h0,sub_zero,post_initial G R hf T N ω] at hy
  exact sub_eq_iff_eq_add.mp hy

/-- Same clock, left rates, right drift and raw jump normalization as
Theory13.Equation. The single good set works at every nonnegative level. -/
theorem equation (hf : Nonneg D f) (hR : 0 ≤ R) (h : Good L T (positive N) ω)
    (i : ℤ) (hi : i ∈ D) :
    post (drift L) R T N f (T,ω) i = f i +
      (∫ s, rawDrift L (active (stop (drift L) R T N f) (post (drift L) R T N f) (s,ω)) i ∂dt T) +
      (Events.rawJump (N i) (Events.threshold L (stop (drift L) R T N f)
        (pre (drift L) R T N f) i) ω).toReal / L.l := by
  obtain ⟨A,ha,hs⟩ := atom_sum L h i hi _ (pre_bound L R hf hR i hi N T)
  rw [hs,clock_integral]
  apply accumulated L R hf h i hi
  exact fun p => (ha p).trans ⟨fun hp => ⟨hi,hp⟩,fun hp => hp.2⟩

/-- No exceptional set depending on the level or the initial profile. -/
theorem source_equation [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Space D} (hy : MeasurePreserving Y P (law D (fullIntensity L T))) :
    ∀ᵐ ω ∂P, ∀ (R : ℝ), 0 ≤ R → ∀ f, Nonneg D f → ∀ i ∈ D,
      post (drift L) R T (driver Y) f (T,ω) i = f i +
        (∫ s, rawDrift L (active (stop (drift L) R T (driver Y) f)
          (post (drift L) R T (driver Y) f) (s,ω)) i ∂dt T) +
        (Events.rawJump (driver Y i) (Events.threshold L (stop (drift L) R T (driver Y) f)
          (pre (drift L) R T (driver Y) f) i) ω).toReal / L.l := by
  filter_upwards [good_ae (axis_pull hy).toSite] with ω h R hR f hf i hi
  exact equation L R hf hR h i hi

def level (x : Profile) (n : ℕ) := mass L x + (n : ℝ) + 1

theorem levels (hf : Nonneg D f) :
    (∀ n, mass L f < level L f n) ∧ (∀ n, 0 ≤ level L f n) ∧ Monotone (level L f) ∧
      ∀ b : ℝ, ∃ n, b < level L f n := by
  have hm : 0 ≤ mass L f := mul_nonneg L.hl.le (Finset.sum_nonneg hf)
  unfold level
  refine ⟨fun n => by linarith [Nat.cast_nonneg (α := ℝ) n],fun n => by positivity,
    fun n k h => by dsimp; gcongr,?_⟩
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact ⟨n,by linarith⟩
end Unified.Theory14.Killed

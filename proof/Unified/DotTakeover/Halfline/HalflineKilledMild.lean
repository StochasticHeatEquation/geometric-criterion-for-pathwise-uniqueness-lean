import Unified.DotTakeover.Halfline.HalflineSeedTransport
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
variable {H : Set ℝ} {d : ℝ} (p : Scheme) {β σ : FiniteMeasure ℝ}
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    (hle : β.toMeasure ≤ σ.toMeasure) (hu : p.A = univ)
    {M : Tape} (hs : Sparse M)
local notation "Y" => killedField H d p β M
local notation "G" => sourceK p (Function.uncurry Y)
include side hb hle hu hs in
theorem marked_step (s : Finset Point) (hS : ∀ᵐ a ∂(M : Measure Point), a ∈ s)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Y t x = temporalSeed H d p.C β s (atomWeight p M Y) t x t +
      ∫ q, slab H d t x p.C t G q := by
  have e := actual_killed_fixed p side hb hle hu hs (t,x)
  change Y t x = markedSeed H d p β M Y (t,x) +
    ∫ q, G q ∂kernel (weight H d p.C) (t,x) at e
  rw [marked_seed_at_end p β hb s hS ht x,weight_integral side] at e
  exact e

include side hb hle hu hs in
theorem marked_composition (s : Finset Point) (hS : ∀ᵐ a ∂(M : Measure Point), a ∈ s)
    {t r : ℝ} (hr : r ∈ Ioo 0 t) (x : ℝ) :
    readK H d t x (Function.uncurry Y) r =
      temporalSeed H d p.C β s (atomWeight p M Y) t x r +
      ∫ q, slab H d t x p.C r G q := by
  let A := fun y => killed H d (t-r) x y * markedSeed H d p β M Y (r,y)
  let B := fun y => killed H d (t-r) x y * (∫ q, slab H d r y p.C r G q)
  have hv := actual_killed_slices (t:=t) (x:=x) p hu side hb hle hs
  have ha : Integrable A := (marked_seed_transport p β side hb s hS hr x).1
  have e (y : ℝ) : killed H d (t-r) x y * Y r y = A y + B y := by
    have eq := marked_step p side hb hle hu hs s hS hr.1 y
    rw [← marked_seed_at_end p β hb s hS hr.1 y] at eq
    rw [eq]
    unfold A B
    ring
  have hi : Integrable B := by
    refine ((hv.space r hr).sub ha).congr ?_
    filter_upwards with y
    exact (sub_eq_iff_eq_add').2 (e y)
  calc
    _ = ∫ y, A y + B y := integral_congr_ae (ae_of_all _ e)
    _ = (∫ y, A y) + (∫ y, B y) := integral_add ha hi
    _ = _ := by
      unfold A B
      rw [(marked_seed_transport p β side hb s hS hr x).2,
        slab_transport (source_slices p hv) hr.2 p.Cpos.le]

def killedShot (H : Set ℝ) (d : ℝ) (ν : Measure Point) (w : Point → ℝ) (t x : ℝ) :=
  ∫ a, killed H d (t-a.1) x a.2.1 * (Ioi (0:ℝ≥0)).indicator (fun _ => w a) a.1 ∂ν

include side hb hle hu hs in
theorem marked_mild_unweighted {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Y t x = seedK H d β (t,x) + killedShot H d (M : Measure Point) (strength p Y) t x -
      p.c * ∫ r in Ioo 0 t, readK H d t x (reaction p (Function.uncurry Y)) r := by
  obtain ⟨s,hS⟩ := hs
  have hs' : Sparse M := ⟨s,hS⟩
  let A := temporalSeed H d p.C β s (atomWeight p M Y) t x
  have hv := actual_killed_slices (t:=t) (x:=x) p hu side hb hle hs'
  have hg := reaction_slices p side t x hv.meas
  have mh := (open_side side).measurableSet
  have ee := marked_remove_rate (c:=p.c) p.Cpos A
    (readK H d t x (Function.uncurry Y))
    (readK H d t x (reaction p (Function.uncurry Y))) (Y t x)
    (temporal_seed_int _ _ _ _ _ _) hv.time hg.time
    ((measurable_const.mul (time_meas mh d t x hv.meas)).sub
      (measurable_const.mul (time_meas mh d t x hg.meas)))
    ((marked_step p side hb hle hu hs' s hS ht x).trans
      (congrArg (fun w => A t + w) (integrated_source p hv le_rfl)))
    (fun a ha => (marked_composition p side hb hle hu hs' s hS ha x).trans
      (congrArg (fun w => A a + w) (integrated_source p hv ha.2.le)))
  rw [ee]
  unfold A
  rw [temporal_seed_sum p.C β s (atomWeight p M Y) ht x]
  unfold killedShot
  congr 1
  congr 1
  have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hS
  rw [← hh,setIntegral_finset s IntegrableOn.finset]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_eq_mul,mul_left_comm]
  rfl

#print axioms marked_step
#print axioms marked_composition
#print axioms marked_mild_unweighted
end SHEClosed.Actual.Takeover.Halfline

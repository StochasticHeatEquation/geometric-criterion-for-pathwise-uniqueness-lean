import Unified.DotTakeover.Halfline.HalflineTemporalSeed
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
variable {H : Set ℝ} {d : ℝ}
def temporalSeed (H : Set ℝ) (d C : ℝ) (β : FiniteMeasure ℝ)
    (s : Finset Point) (b : Point → ℝ) (t x r : ℝ) :=
  pulseAt C 0 (seedK H d β (t,x)) r +
    ∑ a ∈ s, pulseAt C a.1 (killed H d (t-a.1) x a.2.1*b a) r
theorem temporal_seed_int (C : ℝ) (β : FiniteMeasure ℝ)
    (s : Finset Point) (b : Point → ℝ) (t x : ℝ) :
    IntegrableOn (temporalSeed H d C β s b t x) (Ioo 0 t) :=
  (pulseAt_integrable C 0 _ t).add (temporal_seed_integrable s _ _ C t)
theorem temporal_seed_sum (C : ℝ) (β : FiniteMeasure ℝ)
    (s : Finset Point) (b : Point → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    temporalSeed H d C β s b t x t + C * ∫ r in Ioo 0 t, temporalSeed H d C β s b t x r =
    seedK H d β (t,x) + ∑ a ∈ s, killed H d (t-a.1) x a.2.1*b a := by
  unfold temporalSeed
  rw [integral_add (pulseAt_integrable C 0 _ t) (temporal_seed_integrable s _ _ C t)]
  have h := pulseAt_remove C 0 (seedK H d β (t,x)) t le_rfl
  rw [if_pos ht] at h
  have hs := temporal_seed_remove s (fun a => (a.1:ℝ))
    (fun a => killed H d (t-a.1) x a.2.1*b a) C t (fun _ => NNReal.zero_le_coe)
  have eq : (∑ a ∈ s, if (a.1:ℝ) < t then killed H d (t-a.1) x a.2.1*b a else 0) =
      ∑ a ∈ s, killed H d (t-a.1) x a.2.1*b a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : (a.1:ℝ) < t
    · simp [ha]
    · simp [killed,heatKernel,ha]
  rw [eq] at hs
  linarith only [h,hs]

def atomWeight (p : Scheme) (M : Tape) (u : Driven.Profile) (a : Point) :=
  (M : Measure Point).real {a} * (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1

theorem marked_seed_sum {M : Tape} (p : Scheme) (β : FiniteMeasure ℝ) {u : Driven.Profile}
    (s : Finset Point) (hs : ∀ᵐ a ∂(M : Measure Point), a ∈ s)
    (r x : ℝ) :
    markedSeed H d p β M u (r,x) = start H d p.C β (r,x) +
       ∑ a ∈ s, Real.exp (-p.C*(r-a.1))*(killed H d (r-a.1) x a.2.1 * atomWeight p M u a) := by
  unfold markedSeed
  congr 1
  have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
  rw [← hh,setIntegral_finset s IntegrableOn.finset]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_eq_mul]
  unfold atomWeight
  ring

theorem marked_seed_transport (p : Scheme) (β : FiniteMeasure ℝ)
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    {M : Tape} {u : Driven.Profile} (s : Finset Point) (hs : ∀ᵐ a ∂(M : Measure Point), a ∈ s)
    {t r : ℝ} (hr : r ∈ Ioo 0 t) (x : ℝ) :
    Integrable (fun y => killed H d (t-r) x y * markedSeed H d p β M u (r,y)) ∧
    (∫ y, killed H d (t-r) x y * markedSeed H d p β M u (r,y)) =
      temporalSeed H d p.C β s (atomWeight p M u) t x r := by
  let A := fun y => Real.exp (-p.C*r)*(killed H d (t-r) x y * seedK H d β (r,y))
  let B := fun a y => Real.exp (-p.C*(r-a.1)) *
    (killed H d (t-r) x y * (killed H d (r-a.1) y a.2.1*atomWeight p M u a))
  have ha : Integrable A := ((seed_slices side β t x).space r hr).const_mul _
  have hB (a : Point) : Integrable (B a) :=
    ((killed_point_transport side a.1 t r x a.2.1 (atomWeight p M u a) hr.2).1).const_mul _
  have e (y : ℝ) : killed H d (t-r) x y * markedSeed H d p β M u (r,y) =
      A y + ∑ a ∈ s, B a y := by
    rw [marked_seed_sum p β s hs, start_eq_seed d p.C hb hr.1 y,mul_add,Finset.mul_sum]
    congr 1
    · unfold A
      ring
    · apply Finset.sum_congr rfl
      intro a _
      unfold B
      ring
  have hi := integrable_finsetSum s (fun a _ => hB a)
  refine ⟨(ha.add hi).congr (ae_of_all _ fun y => (e y).symm),?_⟩
  calc
    _ = ∫ y, A y + ∑ a ∈ s, B a y := integral_congr_ae (ae_of_all _ e)
    _ = (∫ y, A y) + (∫ y, ∑ a ∈ s, B a y) := integral_add ha hi
    _ = _ := by
      rw [integral_finsetSum s (fun a _ => hB a)]
      unfold temporalSeed
      simp only [pulseAt,hr.1,ite_true,sub_zero]
      congr 1
      · unfold A
        rw [integral_const_mul,seed_transport side β hr x]
      · apply Finset.sum_congr rfl
        intro a _
        unfold B
        rw [integral_const_mul,(killed_point_transport side _ _ _ _ _ _ hr.2).2]
        by_cases h : (a.1:ℝ) < r <;> simp [h]

theorem marked_seed_at_end (p : Scheme) (β : FiniteMeasure ℝ)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    {M : Tape} {u : Driven.Profile} (s : Finset Point) (hs : ∀ᵐ a ∂(M : Measure Point), a ∈ s)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    markedSeed H d p β M u (t,x) =
      temporalSeed H d p.C β s (atomWeight p M u) t x t := by
  rw [marked_seed_sum p β s hs,start_eq_seed d p.C hb ht x]
  unfold temporalSeed
  simp only [pulseAt,ht,ite_true,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (a.1:ℝ) < t
  · simp [h]
  · simp [h,killed,heatKernel]

#print axioms marked_seed_transport
#print axioms marked_seed_at_end
#print axioms temporal_seed_sum
end SHEClosed.Actual.Takeover.Halfline

import Actual.Tape
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}

def earlier (t : ℝ) := {z : Point | 0 < z.1 ∧ (z.1:ℝ) < t}

theorem earlier_meas (t : ℝ) : MeasurableSet (earlier t) :=
  (measurableSet_lt (measurable_const (a:=(0:ℝ≥0))) measurable_fst).inter
    (measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst) (measurable_const (a:=t)))

theorem past_shot (ν : Measure Point) (w : Point → ℝ) (t x : ℝ) :
    Limit.shot ν w t x = ∫ z in earlier t, heatKernel (t-z.1) (x-z.2.1) * w z ∂ν := by
  rw [← integral_indicator (earlier_meas t)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : (z.1:ℝ) < t
  · simp [earlier,h,indicator,mul_ite]
  simp [earlier,h,heatKernel,mt sub_pos.mp h]

theorem force_past (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ)
    (hm : (M : Measure Point).restrict (earlier t) = (M' : Measure Point).restrict (earlier t))
    (he : ∀ᵐ z ∂(M : Measure Point), z ∈ earlier t → u z.1 z.2.1 = v z.1 z.2.1)
    (hrt : r ≤ t) (x : ℝ) :
    forcing p μ d M u r x = forcing p μ d M' v r x := by
  have hs : earlier r ⊆ earlier t := fun z hz => ⟨hz.1,hz.2.trans_le hrt⟩
  have hm' := congrArg (fun ν : Measure Point => ν.restrict (earlier r)) hm
  simp only [Measure.restrict_restrict_of_subset hs] at hm'
  rw [forcing,forcing,past_shot,past_shot,← hm']
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (earlier_meas r)] with z hz hz'
  rw [strength,strength,hz (hs hz')]

theorem field_past (p : Scheme) (μ : FiniteMeasure ℝ) (d : ℝ)
    (hm : (M : Measure Point).restrict (earlier t) = (M' : Measure Point).restrict (earlier t))
    (ht : 0 < t) (x : ℝ) : field p μ d M t x = field p μ d M' t x := by
  have hi (n : ℕ) : ∀ r, 0 < r → r ≤ t → ∀ x, iterate p μ d n M r x = iterate p μ d n M' r x := by
    induction n with
    | zero => exact fun _ _ _ _ => rfl
    | succ n ih =>
      intro r hr hrt y
      exact solve_past p (fun _ _ h => force_past p μ d hm
        (ae_of_all _ fun z hz => ih _ (NNReal.coe_pos.mpr hz.1) hz.2.le _) (h.trans hrt)) hr y
  unfold field
  simp_rw [fun n => hi n t ht le_rfl x]

def Sparse (M : Tape) := ∃ s : Finset Point, ∀ᵐ z ∂(M : Measure Point), z ∈ s

theorem forcing_excessive (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d) (hM : Sparse M)
    (u : Profile) : Excessive (forcing p μ d M u) := by
  obtain ⟨s,hs⟩ := hM
  refine (Excessive.start μ hd).add (v:=Limit.shot (M : Measure Point) (strength p u)) ?_
  let b := fun z : Point => (M : Measure Point).real {z} *
    ((Ioi (0:ℝ≥0)).indicator (fun _ => strength p u z) z.1)
  have hb (z : Point) : 0 ≤ b z := by
    apply mul_nonneg measureReal_nonneg
    apply indicator_nonneg
    exact fun _ _ => mul_nonneg ((Joint.evolution p).bounds _ _).1 (le_max_right _ _)
  have he : Limit.shot (M : Measure Point) (strength p u) =
      fun t x => ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * b z := by
    funext t x
    unfold Limit.shot
    have hh : (M : Measure Point).restrict (s : Set Point) = M := Measure.restrict_eq_self_of_ae_mem hs
    rw [← hh, setIntegral_finset s IntegrableOn.finset]
    apply Finset.sum_congr rfl
    intro z _
    rw [smul_eq_mul,mul_left_comm]
  rw [he]
  exact Excessive.finset s (fun z t x => heatKernel (t-z.1) (x-z.2.1) * b z)
    (fun z => Excessive.point _ _ _ (hb z))

end SHEClosed.Actual.Driven

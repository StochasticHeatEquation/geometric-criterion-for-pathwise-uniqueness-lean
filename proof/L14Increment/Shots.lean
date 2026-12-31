import L14Increment.Feedback

/-! Comparison at a positive time given the actual two histories.
Both histories are images of one finite tape. It is the post-coefficient
jump which must be ordered, not the driving mark itself. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Absorption
variable {U V : Tape} {N : Measure Point} [IsFiniteMeasure N] {f g : Point → Point}

private theorem shot_repr (M : Tape) (w : Point → ℝ) (hm : Sparse M)
    (r : Point → Point) (mr : Measurable r) (hmr : M.toMeasure = N.map r)
    (hr : ∀ z, (r z).1 = z.1 ∧ (r z).2.1 = z.2.1)
    (S : Finset Point) (hs : ∀ᵐ z ∂N, z ∈ S) :
    Limit.shot M.toMeasure w = fun t x => ∑ z ∈ S, heatKernel (t-z.1) (x-z.2.1) *
      (N.real {z} * ((Ioi (0:ℝ≥0)).indicator (fun _ => w (r z)) z.1)) := by
  have int (b : Point → ℝ) : Integrable b (N.map r) := by
    obtain ⟨R,hR⟩ := hm
    rw [← hmr,← Measure.restrict_eq_self_of_ae_mem hR]
    exact IntegrableOn.finset
  funext t x
  unfold Limit.shot
  rw [hmr,integral_map mr.aemeasurable (int _).aestronglyMeasurable]
  have e := setIntegral_finset (μ:=N) S
    (f:=fun z => heatKernel (t-(r z).1) (x-(r z).2.1) *
      ((Ioi (0:ℝ≥0)).indicator (fun _ => w (r z)) (r z).1)) IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem hs] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro z _
  rw [smul_eq_mul,(hr z).1,(hr z).2,mul_left_comm]

theorem shots_order (u v : Point → ℝ)
    (hu : Sparse U) (hv : Sparse V) (mf : Measurable f) (mg : Measurable g)
    (eu : U.toMeasure = N.map f) (ev : V.toMeasure = N.map g)
    (ef : ∀ z, (f z).1 = z.1 ∧ (f z).2.1 = z.2.1)
    (eg : ∀ z, (g z).1 = z.1 ∧ (g z).2.1 = z.2.1)
    (S : Finset Point) (hs : ∀ᵐ z ∂N, z ∈ S) (le : ∀ z ∈ S, u (f z) ≤ v (g z)) :
    Excessive (fun t x => Limit.shot V.toMeasure v t x - Limit.shot U.toMeasure u t x) := by
  let b (r : Point → Point) (w : Point → ℝ) (z : Point) :=
    N.real {z} * ((Ioi (0:ℝ≥0)).indicator (fun _ => w (r z)) z.1)
  have hb (z : Point) (hz : z ∈ S) : 0 ≤ b g v z - b f u z := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    by_cases h : 0 < z.1
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact le z hz
    simp [h]
  rw [shot_repr V v hv g mg ev eg S hs,shot_repr U u hu f mf eu ef S hs]
  let c (z : Point) := max (b g v z - b f u z) 0
  have he := Excessive.finset S (fun z t x => heatKernel (t-z.1) (x-z.2.1) * c z)
    (fun z => Excessive.point _ _ _ (le_max_right _ _))
  convert he using 1
  funext t x
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [show c z = b g v z - b f u z from max_eq_left (hb _ hz),mul_sub]

theorem history_order (b : Scheme) (hm : μ.toMeasure ≤ ν.toMeasure)
    {d : ℝ} (hd : 0 < d) (hu : Sparse U) (hv : Sparse V)
    (mf : Measurable f) (mg : Measurable g)
    (eu : U.toMeasure = N.map f) (ev : V.toMeasure = N.map g)
    (ef : ∀ z, (f z).1 = z.1 ∧ (f z).2.1 = z.2.1)
    (eg : ∀ z, (g z).1 = z.1 ∧ (g z).2.1 = z.2.1)
    (S : Finset Point) (hs : ∀ᵐ z ∂N, z ∈ S)
    (le : ∀ z ∈ S, strength b (Driven.field b μ d U) (f z) ≤
      strength b (Driven.field b ν d V) (g z)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Driven.field b μ d U t x ≤ Driven.field b ν d V t x := by
  have rep (ρ : FiniteMeasure ℝ) {M : Tape} (hm : Sparse M) :
      Driven.field b ρ d M t x = solve b (forcing b ρ d M (Driven.field b ρ d M)) t x := by
    obtain ⟨R,hR⟩ := hm
    exact (stabilize b ρ d R (hR.mono fun _ h _ => h) ht x).2
  have meas (ρ : FiniteMeasure ℝ) (M : Tape) : Measurable (Function.uncurry
      (forcing b ρ d M (Driven.field b ρ d M))) :=
    (forcing_meas b ρ d (Driven.field_meas b ρ d)).comp (f:=fun z => (M,z))
      (measurable_const.prodMk measurable_id)
  rw [rep μ hu,rep ν hv]
  apply solve_order b (meas μ U) (meas ν V) _ ht x
  have he := (start_excess hm hd).add (shots_order _ _ hu hv mf mg eu ev ef eg S hs le)
  convert he using 1
  funext r y
  simp only [Pi.sub_apply,forcing]
  ring

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.shots_order
#print axioms SHEUnified.L14Increment.history_order

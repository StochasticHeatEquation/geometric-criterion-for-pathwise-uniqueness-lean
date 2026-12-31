import Unified.DotTakeover.Halfline.HalflineFullGain
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven Unsmoothed
theorem seed_compare {H : Set ℝ} {d : ℝ} (p : Scheme) {β σ : FiniteMeasure ℝ}
    (side : H = Ioi d ∨ H = Iio d) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    (hle : β.toMeasure ≤ σ.toMeasure) {M : Tape} (hs : Sparse M)
    (u : Driven.Profile) (q : Plane) :
    markedSeed H d p β M u q ≤ fullSeed p σ M u q := by
  unfold markedSeed fullSeed
  refine add_le_add ((initial (β:=β) (σ:=σ) p side hb hle q).2) ?_
  refine integral_mono (sparse_integrable hs _) (sparse_integrable hs _) fun a => ?_
  have hn : 0 ≤ (Ioi (0:ℝ≥0)).indicator (fun _ => strength p u a) a.1 :=
    indicator_nonneg (fun _ _ => strength_nonneg p u a) _
  apply mul_le_mul_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases ht : 0 < q.1-(a.1:ℝ)
  · exact (killed_bounds side ht _ _).2
  · have h : ¬(a.1:ℝ) < q.1 := mt sub_pos.mpr ht
    simp [killed,heatKernel,h]

theorem actual_full_killed_super {H : Set ℝ} {d : ℝ} (p : Scheme) (hu : p.A = univ)
    {β σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {M : Tape} (hs : Sparse M) :
    KilledSuper (H:=H) (d:=d) p β M (field p σ 0 M) := by
  let F := field p σ 0 M
  refine ⟨(field_meas p σ 0).comp (f:=fun z => (M,z)) (measurable_const.prodMk measurable_id),
    full_field_nonneg p σ hs,fun q => ((full_gain_free p hu σ hs q).1).mono_measure (kernel_le side _ _),
    fun q => ?_⟩
  have hi := (full_gain_free p hu σ hs q).1
  have hEq := (full_gain_free p hu σ hs q).2
  exact (add_le_add (seed_compare p side hb hle hs F q)
    (integral_mono_measure (kernel_le side p.C q)
      (ae_of_all _ fun z => gainProfile_nonneg p z (full_field_nonneg p σ hs z.1 z.2)) hi)).trans_eq hEq

theorem actual_killed_domination {H : Set ℝ} {d : ℝ} (p : Scheme) (hu : p.A = univ)
    {β σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {M : Tape} (hs : Sparse M) (q : Plane) :
    killedField H d p β M q.1 q.2 ∈ Icc 0 (field p σ 0 M q.1 q.2) :=
  killed_field_bounded p β side hb hs (actual_full_killed_super p hu side hb hle hs) q

theorem common_killed_domination {H : Set ℝ} {d : ℝ} (p : Scheme) (hu : p.A = univ)
    {β σ : FiniteMeasure ℝ} (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hle : β.toMeasure ≤ σ.toMeasure)
    {M M' : Tape} (hs : Sparse M) (hs' : Sparse M') {t : ℝ} (ht : 0 < t)
    (hcommon : (M : Measure Point).restrict (earlierH H t) = (M' : Measure Point).restrict (earlierH H t))
    (x : ℝ) :
    0 ≤ killedField H d p β M t x ∧
    killedField H d p β M t x ≤ field p σ 0 M t x ∧
    killedField H d p β M t x ≤ field p σ 0 M' t x := by
  have h := actual_killed_domination p hu side hb hle hs (t,x)
  refine ⟨h.1,h.2,?_⟩
  rw [killed_field_past p β (open_side side).measurableSet hcommon ht x]
  exact (actual_killed_domination p hu side hb hle hs' (t,x)).2

#print axioms actual_full_killed_super
#print axioms actual_killed_domination
#print axioms common_killed_domination
end SHEClosed.Actual.Takeover.Halfline

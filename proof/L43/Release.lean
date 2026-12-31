import L43.Patch

/-! The same cap works for every sequence and every choice of band solutions.
No expectation bound is imposed on the global forcing or on the comparison fields. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous] {δ η : ℝ} {g : ScalarField Ω}


variable (R : Budgets F P T G)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem miss_zero :
    Tendsto (fun k => P {ω | R.τ k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  have hm (k) : MeasurableSet {ω | R.τ k ω < (T : WithTop ℝ≥0)} :=
    F.le T _ ((R.stop k).measurableSet_lt T)
  rw [← measure_empty (μ := P)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty hm
  filter_upwards [R.cover] with ω hw
  filter_upwards [hw] with k hk
  exact iff_of_false (not_lt.mpr hk) (notMem_empty _)

include hu hb hm hc in
theorem agrees (hd : 0 ≤ δ) (k : ℕ) (hx : Solves D A T U δ M c u G)
    (hy : Solves D A T U δ M c v (R.Q k)) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ R.τ k ω → vecTest u ω =ᵐ[box T univ] vecTest v ω := by
  have h := stopped_locality D hu hb hm A hc hd (R.stop k) hy.1 hx.1 hy.2.1 hx.2.1
    hy.2.2 hx.2.2 (R.same k)
  filter_upwards [h] with ω hw hk
  filter_upwards [hw,box_bound T] with q hq hT
  exact (hq ((WithTop.coe_le_coe.mpr hT).trans hk)).symm

include hu hb hm hc R in
theorem released_limit (hA : RestrictsHeat A)
    (hε : ∀ j, 0 < ε j) (hd : ∀ j, ε j ≤ M) (he : Tendsto ε atTop (𝓝 0))
    (hx : ∀ j, Solves D A T U (ε j) M c (H j) G)
    (hy : Solves D A T U 0 M c v G) : FieldLimit F P T H v := by
  refine ⟨fun j => (hx j).1,hy.1,fun j => (hx j).2.1,hy.2.1,?_⟩
  choose Y hY using fun j => layers D hu hb hm A hc R hA (hε j).le
  obtain ⟨X,hX⟩ := layers D hu hb hm A hc R hA (le_refl (0:ℝ))
  rw [tendstoInMeasure_iff_dist]
  intro b hb'
  apply ENNReal.tendsto_nhds_zero.mpr
  intro z hz
  obtain ⟨k,hk⟩ := ((miss_zero R).eventually (gt_mem_nhds hz)).exists
  have hl := (killed_band_square_limit D hu hb hm A hc hε hd he
    (fun j => (hY j k).1) (hX k).1 (fun j => (hY j k).2) (hX k).2).2.gap
  rw [tendstoInMeasure_iff_dist] at hl
  have ht := (tendsto_const_nhds (x := P {ω | R.τ k ω < (T : WithTop ℝ≥0)})).add (hl b hb')
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with j hj
  refine le_trans ?_ (le_of_lt hj)
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [agrees D hu hb hm A hc R (hε j).le k (hx j) (hY j k).1,
    agrees D hu hb hm A hc R le_rfl k hy (hX k).1] with ω h1 h2 hw
  rcases lt_or_ge (R.τ k ω) (T : WithTop ℝ≥0) with h|h
  · exact Or.inl h
  right
  have e : lpNorm (vecTest (H j) ω - vecTest v ω) 2 (box T univ) =
      lpNorm (vecTest (Y j k) ω - vecTest (X k) ω) 2 (box T univ) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae ((h1 h).sub (h2 h)))
  change b ≤ dist (lpNorm (vecTest (H j) ω - vecTest v ω) 2 (box T univ)) 0 at hw
  rw [e] at hw
  exact hw

def AllBands (D : MarkedPRM a P F) (A : Heat) (T : ℝ≥0) (U : Set ℝ) (M : ℝ)
    (c v : ScalarField Ω) (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  Capped D A T U M c v G ∧
  (∀ δ : ℝ, 0 ≤ δ → ∃ u, Solves D A T U δ M c u G) ∧
  ∀ (ε : ℕ → ℝ) (H : ℕ → ScalarField Ω), (∀ j, 0 < ε j) → (∀ j, ε j ≤ M) →
    Tendsto ε atTop (𝓝 0) → (∀ j, Solves D A T U (ε j) M c (H j) G) → FieldLimit F P T H v

include hu hb hm hc R in
theorem all_bands (hA : RestrictsHeat A) : ∃ v, AllBands D A T U M c v G := by
  obtain ⟨v,hv⟩ := glue D hu hb hm A hc R hA (le_refl (0:ℝ))
  exact ⟨v,hv,fun _ hd => glue D hu hb hm A hc R hA hd,
    fun _ _ hε hd he hx => released_limit D hu hb hm A hc R hA hε hd he hx hv⟩

include hu hb hc R in
theorem caps_without_moments (hA : RestrictsHeat A) :
    ∃ H : ℕ → ScalarField Ω, ∀ i : ℕ, AllBands D A T U (i+1 : ℝ) c (H i) G :=
  Classical.axiomOfChoice fun i : ℕ =>
    all_bands D hu hb (show 0 < (i+1:ℝ) by positivity) A hc R hA

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.caps_without_moments

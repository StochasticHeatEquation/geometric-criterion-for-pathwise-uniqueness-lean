import Unified.DotTakeover.LocalizedAncestor.CenterSelection

/-!
Transfer from the old-center conclusion alone. The pointwise form
allows different L, C₃, c and first large grid at every (t,y).
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
open Unified.Local17.Physical (powerIndex)
set_option maxHeartbeats 1200000

variable {α γ : ℝ} {S : ℕ → Trial α γ}

theorem piBall_bounds (A : Trial α γ) (s : ℝ≥0) (x r : ℝ) (ω : A.Ω) :
    0 ≤ piBall A s x r ω ∧ piBall A s x r ω ≤ 1 := by
  unfold piBall
  exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans
    ((ENNReal.toReal_mono ENNReal.one_ne_top (profile_total _)).trans_eq ENNReal.toReal_one)⟩

theorem profile_mass_cases (Z : State) :
    (Z.toMeasure.real univ = 0 → ∀ B, (profile Z).real B = 0) ∧
    (0 < Z.toMeasure.real univ → (profile Z).real univ = 1) := by
  constructor
  · intro h B
    rw [profile_real,h,div_zero]
  intro h
  rw [profile_real,div_self h.ne']

/-- Extend the old nonnegative sum by a constant on the complement of U
only for the purpose of applying integrated_lower. Subtract that
constant's integral exactly. -/
theorem lower_on_subset {U : Set (ℝ × ℝ)} (mU : MeasurableSet U)
    {b : ℝ} (hb : 0 ≤ b) {f : ℕ → ℝ × ℝ → ℝ}
    (hi : ∀ n, Integrable (f n) (domain 1))
    (hn : ∀ n p, 0 ≤ f n p)
    (hp : ∀ p ∈ U, Lower b (fun n => f n p)) :
    Lower ((domain 1).real U * b) (fun n => ∫ p, f n p ∂domain 1) := by
  let g := Uᶜ.indicator (fun _ => b)
  have gi : Integrable g (domain 1) := (integrable_const b).indicator mU.compl
  have ge : (∫ p, g p ∂domain 1) = (1/2 - (domain 1).real U)*b := by
    unfold g
    rw [integral_indicator mU.compl, setIntegral_const,
      smul_eq_mul,measureReal_compl mU,domain_volume]
  have h : Lower (b/2) (fun n => ∫ p, f n p + g p ∂domain 1) := by
    apply integrated_lower hb (fun n => (hi n).add gi)
    · exact fun n p => add_nonneg (hn n p) (indicator_nonneg (fun _ _ => hb) _)
    intro t _ y _
    change Lower b (fun n => f n (t,y) + g (t,y))
    by_cases h : (t,y) ∈ U
    · simpa only [g,indicator_of_notMem (show (t,y) ∉ Uᶜ from not_not.mpr h),add_zero]
        using hp (t,y) h
    refine ⟨fun _ => 0,fun _ => le_rfl,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
    have e : g (t,y) = b := indicator_of_mem (mem_compl h) _
    rw [e,sub_zero]
    exact le_add_of_nonneg_left (hn n _)
  obtain ⟨e,nn,lim,low⟩ := h
  refine ⟨e,nn,lim,?_⟩
  filter_upwards [low] with n h
  rw [integral_add (hi n) gi, ge] at h
  linarith only [h]

theorem ancestorBound_pointwise (h : AncestorBound S) : PointwiseAncestors S := by
  obtain ⟨L,B,c,hL,hB,hc,h⟩ := h
  intro t ht y hy
  exact ⟨L,B,c,hL,hB,hc,h.mono fun N hN => hN t ht y hy⟩

theorem localized_pointwise (old : PointwiseAncestors S)
    {H₀ D₀ : ℝ} (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      Lower (c*N) (fun n => sampled (S n) H₀ D₀ C₂ N) := by
  obtain ⟨j,hj⟩ := select_centers old
  let U := goodCenters S j
  let L := (j.1:ℝ)+1
  let c := 1/((j.2.1:ℝ)+1)
  let k := powerIndex α γ
  have hL : 0 < L := by unfold L; positivity
  have hc : 0 < c := by unfold c; positivity
  have hD' : 0 < D₀ := by linarith
  have hf := factor_pos hD' hL k
  have hU : 0 < (domain 1).real U := hj
  refine ⟨threshold D₀ L L k,(domain 1).real U*c/factor D₀ L k,threshold_pos hD' hL k,
    div_pos (mul_pos hU hc) hf,?_⟩
  filter_upwards [eventually_ge_atTop j.2.2,small_indices L] with N hN hs
  let f (n : ℕ) := atPoint (S n) L L N
  have low : Lower ((domain 1).real U * (c*N)) (fun n => ∫ p, f n p ∂domain 1) := by
    apply lower_on_subset (goodCenters_meas S j) (by positivity)
    · exact fun n => original_int (S n).law.2 L L k N
    · exact fun n => original_nonneg (S n).Q (S n).X (S n).Y L L k N
    intro p hp
    exact mem_iInter.mp (mem_iInter.mp hp N) hN
  rw [show (domain 1).real U*c/factor D₀ L k * N =
    (domain 1).real U*(c*N)/factor D₀ L k by ring]
  refine transfer_lower hf low (fun n => ?_)
  rw [← sampled_eq]
  exact sum_move (S n).law.2 hH hD hL N hs

/-- The only analytic input is the old-center assertion at each point.
The sampling convention is used for grid availability. -/
theorem localized_ancestor_sum_from_old (data : Sampling S)
    (old : ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 →
      ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, c*N - e n ≤
            ∑ i ∈ half N,
              let k := powerIndex α γ
              let h := scale i
              let s := (t-h).toNNReal
              h ^ (-(k+1/2)) * ∫ ω,
                {w | HeatStart.evolve ((S n).Y s w) h y ≤ C₃*h^k}.indicator
                  (piBall (S n) s y (L*Real.sqrt h)) ω ∂(S n).Q)
    {H₀ D₀ : ℝ} (hH : 32 ≤ H₀) (hD : 2*(2*H₀+4) ≤ D₀) :
    let k := powerIndex α γ
    let a := k + 1/2
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (∀ i ∈ half N, 3 ≤ i ∧ 1 ≤ visits (unitTime D₀ i) data.b a) ∧
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, c*N - e n ≤
          ∑ i ∈ half N,
            let h := scale i
            let u := h / D₀
            let r := Real.sqrt u
            u^(-a) * ∫ t in Icc (5/4:ℝ) (3/2), ∫ x in Icc (-2:ℝ) 2,
              let s₀ := (t-h).toNNReal
              let A := {ω | HeatStart.evolve ((S n).Y s₀ ω) ((2*H₀+4)*u) x ≤ C₂*u^k}
              ∫ ω, A.indicator (piBall (S n) s₀ x r) ω ∂(S n).Q := by
  intro k a
  have ha : PointwiseAncestors S := by
    intro t ht y hy
    obtain ⟨L,B,c,hL,hB,hc,h⟩ := old t ht y hy
    refine ⟨L,B,c,hL,hB,hc,?_⟩
    filter_upwards [h] with N hN
    obtain ⟨e,lim,low⟩ := hN
    exact lower_of_error lim low
  obtain ⟨C₂,c,hC,hc,h⟩ := localized_pointwise ha hH hD
  refine ⟨C₂,c,hC,hc,?_⟩
  filter_upwards [grid_ready data (by linarith : 0 < D₀),h] with N ready low
  exact ⟨ready,low⟩

end Unified.DotTakeover.LocalizedAncestor

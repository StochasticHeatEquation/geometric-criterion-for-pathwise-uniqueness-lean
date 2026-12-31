import SignedTest

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous] {M : Model (sites n)}
    {x₀ : State (sites n)} {Y : ℝ≥0 → Ω → State (sites n)}
    {φ : State (sites n) → ℝ} {t : ℝ≥0}

theorem white_step_down (hp : 0 ≤ x₀) (hy : cellEquation (.white W) M x₀ Y)
    (i : sites n) {a b : ℝ≥0} (hab : a < b) (ht : b ≤ t)
    {H : ℝ≥0 → Ω → ℝ} (hm : Measurable[aug P (W.rawFiltration a)] (H a))
    (hn : ∀ᵐ ω ∂P, 0 ≤ H a ω) (ha : Measurable[F a] (H a)) (hi : MemLp (H a) 2 P)
    (hf : Measurable φ) (hd : Antitone φ) {K : ℝ} (hk : ∀ y, ‖φ y‖ ≤ K) :
    DownRead P (fun ω => φ (Y t ω)) (stepPay W (spatial M i) H a b) := by
  let A := (spatial M i).rectangle a b
  let R (ω : Ω) := φ (Y t ω)
  let D (k : ℕ) (ω : Ω) := min (k:ℝ) (H a ω)
  let V (k : ℕ) (ω : Ω) := D k ω * W.value A ω * R ω
  have hs (k : ℕ) : (∫ ω, V k ω ∂P) ≤ 0 := by
    have hD : Measurable[drivingPast (.white W) a] (D k) := by
      let : MeasurableSpace Ω := aug P (W.rawFiltration a)
      exact measurable_const.min hm
    have hb : ∀ᵐ ω ∂P, D k ω ∈ Icc 0 (k:ℝ) :=
      hn.mono fun ω h => ⟨le_min (by positivity) h,min_le_left _ _⟩
    have hh := (cell_noise_sign_expectation (.white W) M i hab ht
      (Nat.cast_nonneg k) hb hD hf hd hk hp hy).2
    have hx : (fun ω => D k ω * rectangleNoise (.white W) M i a b ω * φ (Y t ω)) =
        fun ω => Real.sqrt 2 * V k ω := by
      funext ω
      change D k ω * (Real.sqrt 2 * W.value A ω) * R ω =
        Real.sqrt 2 * (D k ω * W.value A ω * R ω)
      ring
    rw [hx,integral_const_mul] at hh
    exact nonpos_of_mul_nonpos_right hh (by positivity)
  have mr : Measurable R := hf.comp (cell_measurable _ _ hy t)
  have ii : Integrable (fun ω => H a ω * W.value A ω * R ω) P :=
    ((reads_second (slice_reads W (spatial M i) hab.le ha hi)).1.integrable
      (by norm_num)).mul_bdd mr.aestronglyMeasurable (ae_of_all _ fun _ => hk _)
  suffices hl : Tendsto (fun k => ∫ ω, V k ω ∂P) atTop
      (𝓝 (∫ ω, H a ω * W.value A ω * R ω ∂P)) from
    ⟨ii,le_of_tendsto hl (Eventually.of_forall hs)⟩
  refine tendsto_integral_of_dominated_convergence
    (fun ω => ‖H a ω * W.value A ω * R ω‖) ?_ ii.norm ?_ ?_
  · intro k
    exact (((measurable_const.min (ha.mono (F.le a) le_rfl)).mul
      (W.measurable A)).mul mr).aestronglyMeasurable
  · intro k
    filter_upwards [hn] with ω hw
    have h₀ : 0 ≤ D k ω := le_min (by positivity) hw
    simp only [V,norm_mul,Real.norm_of_nonneg h₀,Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (norm_nonneg _)) (norm_nonneg _)
  · apply ae_of_all
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (H a ω))] with k hk'
    simp only [V,D,min_eq_right hk']

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.white_step_down
#print axioms Unified.Theory12.DC30.white_step_down

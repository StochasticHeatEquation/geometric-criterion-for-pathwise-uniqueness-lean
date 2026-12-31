import G19TriangleRecovery
import G19OrderedNoise

open ProbabilityTheory MeasureTheory Set Filter Unified Unified.Mild Unified.Stable SheTheorem
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Limit DotIntegrals.Recorded
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Λ → E} {Z : Ω → E} {π : E → Space × Space} {k : ℕ → ℕ}
    {R : E → ArrayR} {idx : Record}
    {un vn : ℕ → Paths.Field Λ} {u v : Paths.Field Ω}
    {r : Range} {g : Test} {a : Stable.Index}
    {γ : ℝ} {δ : FiniteMeasure ℝ}
variable (o : Observation Q G P F X Z π k R un vn u v)
variable {μ : FiniteMeasure ℝ} {U : Paths.Process Ω}

/-- Integrated form on the prelimit space. Even the exceptional time sets
are allowed to depend on the test and the stage. -/
theorem average_residual {Y : ℕ → Λ → Space} {I : ℕ → ℝ≥0 → Test → Λ → ℝ}
    (hp : ∀ i, represents Q read (Y i) (vn i)) (ti : ∀ i, Tests Q (I i))
    (h : ∀ i, Averaged Q δ (vn i) (I i)) :
    RationalResidual Q δ Y (fun i f => rampAt (I i) f) := by
  intro f hf q hq i
  let b := f.toBoundedContinuousFunction
  let g := SHEClosed.Actual.second f hf
  let m₀ := ∫ y, f y ∂δ
  let A (w : Λ) (s : ℝ) := I i s.toNNReal (flat b) w
  have ibp : TimeIBP Q A (rampAt (I i) b) :=
    horizon_ibp (I i) (fun s => I i s (flat b)) b ((ti i).path b) ((ti i).zero b)
      ((ti i).blocks b)
  filter_upwards [hp i,h i f hf,ibp.1,ibp.2 q hq] with w rep hw hi hq'
  have eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), pairing read φ (Y i w) t =
      ∫ y, (vn i t.toNNReal w y : ℝ) * φ y := by
    filter_upwards [rep] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  have er : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      driftResidual (pairing read b) (pairing read g) (Y i w) t = m₀ + A w t := by
    filter_upwards [hw,eq b,ae_restrict_mem measurableSet_Ioi] with t ht hb ht'
    unfold driftResidual
    rw [hb,intervalIntegral.integral_of_le (mem_Ioi.mp ht').le,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))]
    apply sub_eq_iff_eq_add.mpr
    rw [add_right_comm m₀ (A w t)]
    exact ht
  obtain ⟨N,hN⟩ := exists_nat_gt (q:ℝ)
  have ha : IntervalIntegrable (A w) volume 0 q := (hi N).mono_set (by
    rw [uIcc_of_le hq.le,uIcc_of_le (hq.trans hN).le]
    exact Icc_subset_Icc le_rfl hN.le)
  calc
    _ = ∫ s in (0:ℝ)..q, m₀ + A w s := by
      rw [intervalIntegral.integral_of_le hq.le,intervalIntegral.integral_of_le hq.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self er)
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const ha,hq',
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem white_coupling (h : Admissible 2 γ) {B : WhiteNoise Q G}
    {W D A : WhiteNoise P F} (pair : whitePair W D)
    (hu : Gaussian.WeakSolution W γ μ U u)
    (rb : ∀ i, WhiteRecord B idx (R ∘ X i)) (rd : WhiteRecord D idx (R ∘ Z))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (stageWhite o h B i) f))
    (rot : WhiteRotation W D A (leftWeight 2 γ u v) (rightWeight 2 γ u v)) :
    ∃ V : Paths.Process Ω, WhiteOutput W D A γ μ δ U V u v := by
  obtain ⟨V,hV,_,eq⟩ := white_increment o h rb rd res
  exact ⟨V,white_output pair hu hV eq (white_substitution h.power o.after.pu o.after.pv rot)⟩

include o in
theorem marked_coupling (h : Admissible a.val γ) {B : MarkedPRM a Q G}
    {W D A : MarkedPRM a P F} (pair : markedPair W D)
    (hu : LocalWeakSolution W γ μ U u)
    (rb : ∀ i, StableRecord B idx (R ∘ X i)) (rd : StableRecord D idx (R ∘ Z))
    {I : ℕ → ℝ≥0 → Test → Λ → ℝ}
    (hi : ∀ i, MarkTests B ((exponent h).stageField (k i) (un i) (vn i)) (I i))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (I i) f))
    (rot : MarkedRescaling W D A (leftWeight a.val γ u v) (rightWeight a.val γ u v)) :
    ∃ V : Paths.Process Ω, MarkedOutput W D A γ μ δ U V u v := by
  obtain ⟨V,hV,eq⟩ := marked_increment (I:=I) o h rb rd hi res
  exact ⟨V,marked_output pair hu hV eq (marked_substitution h.power o.after.pu o.after.pv rot)⟩

end SHEUnified.Group19.Triangle.Slab
end

import Group12Main.CapWindow
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


lemma terminal_mean (K : Law) {f : State → ℝ} (mf : Measurable f) (b k : ℝ) (μ : FM) :
    act (full K k b) (restoreZero 0 f) μ =
      ∫ ν, terminal b k f ν ∂K (1-b).toNNReal μ := by
  rw [act,full,Kernel.map_apply _ (focus_meas _ _ _),
    integral_map (focus_meas _ _ _).aemeasurable (restore_meas mf).aestronglyMeasurable] <;> rfl

theorem terminal_int (a : actualLaw.{0} K α γ) (hb : b ∈ Ioc (0:ℝ) 1) (k : ℝ)
    {f : State → ℝ} (mf : Measurable f)
    (bd : CombinedBound V (modulus Y cost (1/8)) f A) (μ : FM) :
    Integrable (terminal b k f) (K (1-b).toNNReal μ) := by
  have i : Integrable (restoreZero 0 f) (full K k b μ) := by
    obtain ⟨N,S,_,_,_,dom,_⟩ := bd
    exact ((wide_integrable hb.1 μ (((actual_states a).1 μ).heat b hb) k).const_mul N).mono'
      (restore_meas mf).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact restore_size dom y)
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    integrable_map_measure (restore_meas mf).aestronglyMeasurable
      (focus_meas _ _ _).aemeasurable] at i
  exact i

/-- A direct proof of uniform smoothing for starts on a common compact.
    The limit start is included as index zero in the same estimates,
    including when it is the zero measure. -/
theorem actual_uniform (a : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    {x : ℕ → FM} {y : FM} (tx : Tendsto x atTop (𝓝 y))
    {S : Set ℝ} (cs : IsCompact S) (sx : ∀ n, (x n).toMeasure Sᶜ = 0)
    (sy : y.toMeasure Sᶜ = 0)
    (f : ℕ → State → ℝ) (mf : ∀ i, Measurable (f i))
    (bd : ∀ i, CombinedBound V (modulus Y cost (1/8)) (f i) A)
    (he : 0 < ε) :
    let Q := full K (powerIndex α γ) b
    ∀ᶠ n in atTop, ∀ i,
      |act Q (restoreZero 0 (f i)) (x n) - act Q (restoreZero 0 (f i)) y| ≤ ε := by
  let k := powerIndex α γ
  let T := (1-b).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr hb.2)
  letI := (facts a).markov T
  let u : ℕ → FM := fun n => Nat.casesOn n y x
  have tu : Tendsto u atTop (𝓝 y) := (tendsto_add_atTop_iff_nat (f := u) 1).mp tx
  have su (n) : (u n).toMeasure Sᶜ = 0 := by cases n with
    | zero => exact sy
    | succ j => exact sx j
  let Q := fun n => K T (u n)
  have prb (μ : FM) : IsProbabilityMeasure (K T μ) := inferInstance
  have pQ : ∀ n : ℕ, IsProbabilityMeasure (Q n) := fun n => prb (u n)
  let w := sliceBudget b k
  let F := fun ν i => terminal b k (f i) ν
  have pa : 0 ≤ A := by
    obtain ⟨N,H,n,h,l,_⟩ := bd 0
    exact (add_nonneg n h).trans l
  have pp : 0 < A+1 := by positivity
  have pe : 0 < ε/7 := by positivity
  obtain ⟨B,pB,iw,cost⟩ := charge_means a T hb.1 k tu
  obtain ⟨t,d,g,pd,lo,hi⟩ := choose_cutoff pp pB pe
  obtain ⟨α',pα',pay'⟩ := price_window A t pe
  obtain ⟨R,η,pη,window⟩ := probe_window hb.1 k t pα'
  obtain ⟨δ,pδ,laws⟩ := actual_good a ht tu cs su w t R pη pd
  obtain ⟨I,fi,h,r,pr,lips,close⟩ := window δ pδ
  have conv := cube_means a ht h lips tx
  have mw : Measurable (sliceBudget b k) := by
    have m0 : Measurable (fun μ : FM => (μ.mass:ℝ)) := by
      simp_rw [← mass_univ,Measure.real]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp
        (show Measurable (fun μ : FM => μ.toMeasure) from measurable_subtypeVal)).ennreal_toReal
    exact measurable_const.add (measurable_const.mul m0)
  have read := @via_finite (Resolve.Cube I) FM ℕ _ _ _ _ _ Q pQ
    (A+1) B t d (ε/7) w (cubePoint h) (cube_meas h) conv
    pp (zero_lt_one.trans_le g) pe pd lo hi mw iw cost
    (fun μ => zero_le_one.trans (charge_bounds hb.1 k μ).1)
    F (fun i => (restore_meas (mf i)).comp (focus_meas b k 0))
    (fun n i => terminal_int a ⟨hb.1,hb.2.le⟩ k (mf i) (bd i) (u n))
    (fun μ i => terminal_cost hb.1 k (bd i) μ)
    _ laws (fun _ hμ => hμ.1) r pr
    (fun μ hμ ν hν c i => (terminal_close hb.1 k (bd i) hμ.1 hν.1
      (close μ hμ ν hν c)).trans pay')
  dsimp only
  filter_upwards [read] with n hn
  intro i
  rw [terminal_mean K (mf i),terminal_mean K (mf i)]
  exact (hn i).trans_eq (by ring)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.terminal_mean
#print axioms SHEUnified.Group12.Slice.terminal_mean
#check SHEUnified.Group12.Slice.terminal_int
#print axioms SHEUnified.Group12.Slice.terminal_int
#check SHEUnified.Group12.Slice.actual_uniform
#print axioms SHEUnified.Group12.Slice.actual_uniform

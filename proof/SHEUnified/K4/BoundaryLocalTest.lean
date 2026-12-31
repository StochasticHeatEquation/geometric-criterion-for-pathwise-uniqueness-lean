import Unified.Theory02.WeakLocalMass
import SHEUnified.K4.TwoCenterMoment

open MeasureTheory ProbabilityTheory Filter Set Unified SheTheorem
open SHEClosed.Actual SHEClosed.Joint CriticalGeometry
open scoped NNReal ENNReal Topology CompactlySupported

namespace SHEUnified.K4
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {Φ : FiniteMeasure ℝ → ℝ} {B : Ω → Measure ℝ}
    {k α γ D θ ρ T L : ℝ}

/-- Drop the first term only for computing the limit. Construct a version
measurable in the dyadic past and identify it by uniqueness on real tests. -/
theorem dyadic_boundary_version
    (path : Paths.PathData P F α μ X u) (ht : 0 < T) (mf : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∃ V, boundaryLimit P F Φ X k ρ ht V ∧ B =ᵐ[P] V := by
  let f := dyadicField Φ X k ρ T
  let Y := fieldMeasure f
  have tail : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n => Y n w) (B w) := by
    filter_upwards [lim] with w hw
    refine ⟨hw.1, fun g => ?_⟩
    have eq (n : ℕ) : Y n w = volume.withDensity
        (boundaryDensity Φ X k ρ T (T * (1/2:ℝ)^(n+1)) w) := by
      rw [div_pow, one_pow, ← div_eq_mul_one_div]
      rfl
    simp_rw [eq]
    exact (hw.2 g).comp (tendsto_add_atTop_nat 1)
  have ad := dyadicMeas path mf ht k ρ
  have nn := dyadicNonneg dom ht X k ρ
  have meas (g : C_c(ℝ, ℝ)) (n : ℕ) :
      Measurable[⨆ j, dyadicInfo F ht j] fun w => ∫ x, g x ∂Y n w := by
    have eq (w : Ω) : (∫ x, g x ∂Y n w) = testPair g (f n) w :=
      testPairDensity g ((ad n).mono
        (MeasurableSpace.prod_mono ((dyadicInfo F ht).le n) le_rfl) le_rfl) (nn n) w
    simp_rw [eq]
    exact (@testPairMeas Ω (dyadicInfo F ht n) g _ (ad n)).measurable.mono
      (le_iSup (fun j => dyadicInfo F ht j) n) le_rfl
  obtain ⟨V,mV,fin,hV⟩ := randomRiesz (P := P) Y (dyadicFinite dom ht X k ρ) meas
    (fun g => tail.mono fun w hw => ⟨_,hw.2 g⟩)
  refine ⟨V, ⟨mV,fin,hV⟩, ?_⟩
  filter_upwards [tail,hV] with w hb hv
  let := hb.1
  let := fin w
  exact Measure.ext_of_integral_eq_on_compactlySupported
    (fun g => tendsto_nhds_unique (hb.2 g) (hv.1 g))

/-- Include time zero through the initial condition. Positive times use
only the first moment, separately for each deterministic time. -/
theorem zero_not_marked (ini : ∀ᵐ w ∂P, X 0 w = 0) (mass : massInput P 0 X)
    (hl : 0 < L) (t s k x : ℝ) :
    ∀ᵐ w ∂P, ¬ hitBox L (zoomState (X t.toNNReal w) s k x) := by
  have hx : ∀ᵐ w ∂P, X t.toNNReal w = 0 := by
    by_cases ht : 0 < t
    · obtain ⟨hi,hu⟩ := mass t ht
      have hn : 0 ≤ (fun w => (X t.toNNReal w : Measure ℝ).real univ) :=
        fun _ => measureReal_nonneg
      have hm := (integral_eq_zero_iff_of_nonneg hn hi).mp
        (le_antisymm (by simpa using hu) (integral_nonneg hn))
      filter_upwards [hm] with w hw
      apply Subtype.ext
      change (X t.toNNReal w : Measure ℝ) = 0
      exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw)
    · rwa [Real.toNNReal_of_nonpos (le_of_not_gt ht)]
  filter_upwards [hx] with w hw
  have hz : zoomState 0 s k x = 0 := focusZero s k x
  rw [hw,hz]
  intro h
  exact (not_le_of_gt (inv_pos.mpr hl)) (by simpa [heatMoment] using h.1)

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {K : ℝ≥0 → Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)}

set_option maxHeartbeats 1200000 in
/-- The bound applies to the given vague limit itself. The constant is
chosen before the scale and centre. The case j = 0 conditions at time 0. -/
theorem boundary_local_test
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hl : 0 < L) (hr : 0 < ρ) (hr' : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (x : ℝ), ∀ᵐ w ∂P,
      let s := T * (1/2:ℝ)^j
      hitBox L (zoomState (X (T-s).toNNReal w) s (scaling α γ) x) →
      c ≤ P[{ω | 0 < B ω (Ioo (x-Real.sqrt s) (x+Real.sqrt s))}.indicator
        (fun _ => (1:ℝ)) | F (T-s).toNNReal] w := by
  by_cases box : ¬ ∃ ν, hitBox L ν
  · exact ⟨1,one_pos,fun _ _ => Eventually.of_forall fun _ h => (box ⟨_,h⟩).elim⟩
  have data : Paths.PathData P F α μ X u ∧ massInput P μ X := by
    rcases sol with ⟨W,w,rfl,_⟩ | ⟨δ,N,w,rfl,_⟩
    · exact ⟨Regularity.gaussian_paths w,(gaussianMassVariation w).1⟩
    · exact ⟨Regularity.stable_paths w,(stableMassVariation w).1⟩
  by_cases hμ : μ = 0
  · subst μ
    refine ⟨1,one_pos,fun j x => ?_⟩
    let s := T * (1/2:ℝ)^j
    filter_upwards [zero_not_marked data.1.initial data.2 hl (T-s) s (scaling α γ) x] with w hw
    exact fun h => (hw h).elim
  obtain ⟨V,hV,hBV⟩ := dyadic_boundary_version data.1 ht mf dom lim
  obtain ⟨A,hw⟩ := spectral_five_weights wider
  obtain ⟨c,hc,bound⟩ := Theory02.weak_local_mass_detection (β := 1/2)
    sol hμ ht hl ⟨1,le_rfl,by norm_num⟩ hr hr' mf dom low hθ reg hw
    (eigen (1/2) (by norm_num) (by norm_num)) hV
  refine ⟨c,hc,fun j x => ?_⟩
  let s := T * (1/2:ℝ)^j
  let O := Ioo (x-Real.sqrt s) (x+Real.sqrt s)
  have eq : {ω | 0 < B ω O}.indicator (fun _ => (1:ℝ)) =ᵐ[P]
      {ω | 0 < V ω O}.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hBV] with w he
    simp only [Set.indicator, mem_ofPred_eq, he]
  filter_upwards [bound j x, condExp_congr_ae (m := F (T-s).toNNReal) eq] with w hw' he
  exact fun h => (hw' h).trans_eq he.symm

end SHEUnified.K4

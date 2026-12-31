import Unified.DotTakeover.G04Laplace.G04FinalManuscriptR1
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {a γ q k C t : ℝ}

theorem predictable_window_mass_v20 (path : Paths.WeakData P F a μ X u)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) (ht : 0 < t) :
    let K := ((2*(predictCMass 0 t (k) γ (C)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  let H := predictCMass μ t k γ C
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hH : 0 ≤ H := predictCMass_nonneg μ ht k γ hc
  refine ⟨show 0 ≤ (2*H)^q*(1+c^q) by positivity,?_⟩
  intro a₀ ha
  have hm := predictable_norm_mass path smoothing hk hg hg' hc hq t
  have hle : (volume.restrict (Icc a₀ t)).prod (volume : Measure ℝ) ≤
      (volume.restrict (Ioc 0 t)).prod volume := by
    apply Measure.prod_mono _ le_rfl
    have hsubset : Icc a₀ t ⊆ Ioc (0:ℝ) t := fun _ hz => ⟨ha.trans_le hz.1,hz.2⟩
    exact Measure.restrict_mono hsubset le_rfl
  have hs : ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod (volume : Measure ℝ), a₀ ≤ z.1 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono fun _ hz => hz.1
  filter_upwards [ae_mono hle hm,hs] with z hz hsz
  exact power_mass_window ha hsz (zero_lt_one.trans_le hq) hH (by positivity) (by positivity) hz

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

/-- Uniform mass-sensitive interior q moment for the original stable
weak solution, for every q in the original permitted range. -/
theorem stable_predictable_window_mass_v20 (h : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) (hqα : q < α.val) :
    let K := ((2*(predictCMass 0 t (scaling α.val γ) γ (jumpBound α γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have ha0 := zero_lt_one.trans α.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hmul := mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling α.val γ := div_pos (by linarith [α.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound α γ q := ENNReal.toReal_nonneg
  exact predictable_window_mass_v20 h.paths (stable_smoothed h hq hqα) hk hg0 h.admissible.2.le hc hq ht

/-- The same initial-mass-sensitive estimate for the original Gaussian
weak solution, with no small-time loss in its mass-independent term. -/
theorem gaussian_predictable_window_mass_v20 (h : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) :
    let K := ((2*(predictCMass 0 t (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᵐ z ∂(volume.restrict (Icc a₀ t)).prod volume,
        (∫⁻ ω, (u z.1.toNNReal ω z.2 : ℝ≥0∞)^q ∂P) ≤
          ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  exact predictable_window_mass_v20 h.paths (gaussian_smoothed h hq) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le ENNReal.toReal_nonneg hq ht

end SHEClosed.Actual

namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {α γ q k C t : ℝ}

/-- Uniform q moment of every positive-lag state smoothing at every
deterministic positive interior time, including all deterministic grid
times. The same mass-sensitive small-time factor as the actual density
estimate is retained. No expectation of a pathwise supremum is needed. -/
theorem smoothed_window_mass_v20 (path : Paths.WeakData P F α μ X u)
    (smoothing : ∀ T, ∃ J, Operator P X T J ∧ SmoothedBound P μ J T k γ q C)
    (hk : 0 < k) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hc : 0 ≤ C) (hq : 1 ≤ q) (ht : 0 < t) :
    let K := ((2*(1 + (C)*((t+1)^(k) + (t+1)^((k)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  let H := 1 + C*((t+1)^k + (t+1)^(k*(1-γ)))
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨show 0 ≤ (2*H)^q*(1+c^q) by positivity,?_⟩
  intro a₀ ha s hs δ hd hd' x
  have hsp : s ∈ Ioc 0 t := ⟨ha.trans_le hs.1,hs.2⟩
  obtain ⟨J,op,hbound⟩ := smoothing s.toNNReal
  have hd0 := Real.sqrt_pos.mpr hd
  have hd1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_sqrt hd').trans_eq (by simp)
  have hnorm := heat_norm_mass path hsp op hbound hk hg hg' hc hq hd0 hd1 x
  rw [Real.sq_sqrt hd.le] at hnorm
  have hmeas : Measurable (fun ω => HeatStart.evolve (X s.toNNReal ω) δ x) :=
    Absorption.joint_heat.comp (((path.adapted s.toNNReal).mono (F.le _) le_rfl).prodMk
      (measurable_const.prodMk measurable_const))
  have hq0 := zero_lt_one.trans_le hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le] at hnorm
  simp only [Real.eNorm_of_nonneg (HeatStart.nonneg _ _ _)] at hnorm
  change _ ^ (1/q:ℝ) ≤ ENNReal.ofReal (H*(1+(μ.toMeasure.real univ*c)*s^(-(1/2:ℝ)))) at hnorm
  exact power_mass_window ha hs.1 hq0 hH (by positivity) (by positivity) hnorm

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem stable_smoothed_window_mass_v20 (h : Stable.LocalWeakSolution D γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) (hqα : q < a.val) :
    let K := ((2*(1 + (jumpBound a γ q)*((t+1)^(scaling a.val γ) + (t+1)^((scaling a.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have ha0 := zero_lt_one.trans a.property.1
  have hg0 := (div_nonneg zero_le_one ha0.le).trans h.admissible.1
  have hmul := mul_lt_mul_of_pos_left h.admissible.2 ha0
  have hk : 0 < scaling a.val γ := div_pos (by linarith [a.property.2]) (by linarith)
  have hc : 0 ≤ jumpBound a γ q := ENNReal.toReal_nonneg
  exact smoothed_window_mass_v20 h.paths (stable_smoothed h hq hqα) hk hg0 h.admissible.2.le hc hq ht

theorem gaussian_smoothed_window_mass_v20 (h : Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < t) (hq : 1 ≤ q) :
    let K := ((2*(1 + (whiteBound γ q)*((t+1)^(scaling 2 γ) + (t+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)); 0 ≤ K ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ s : ℝ, s ∈ Icc a₀ t →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X s.toNNReal ω) δ x)^q ∂P) ≤
        ENNReal.ofReal (K*(1+a₀^(-q/2)*(μ.toMeasure.real univ)^q)) := by
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  exact smoothed_window_mass_v20 h.paths (gaussian_smoothed h hq) hk
    (le_trans (by norm_num) h.admissible.1) h.admissible.2.le ENNReal.toReal_nonneg hq ht

end SHEClosed.Actual

open SHEClosed.Actual Unified.Theory01.PowerHeat
open scoped BoundedContinuousFunction

namespace G04.Dual.Grid
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ν₀ : FiniteMeasure ℝ} {R : ℝ≥0} {q γ : ℝ}
    [F.IsComplete P] [F.IsRightContinuous]

theorem stable_uniform_window_moments_v20 {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) (hqα : q < a.val) :
    let K := (((2*(predictCMass 0 (R:ℝ) (scaling a.val γ) γ (jumpBound a γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (jumpBound a γ q)*(((R:ℝ)+1)^(scaling a.val γ) + ((R:ℝ)+1)^((scaling a.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧ ∀ (T : ℝ≥0) (a₀ : ℝ), 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨hp,hpred⟩ := SHEClosed.Actual.stable_predictable_window_mass_v20 hx (NNReal.coe_pos.mpr hR) hq1 hqα
  obtain ⟨hs,hsm⟩ := SHEClosed.Actual.stable_smoothed_window_mass_v20 hx (NNReal.coe_pos.mpr hR) hq1 hqα
  exact ⟨add_nonneg hp hs,fun T a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩

theorem gaussian_uniform_window_moments_v20 {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (hR : 0 < R) (hq1 : 1 ≤ q) :
    let K := (((2*(predictCMass 0 (R:ℝ) (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (whiteBound γ q)*(((R:ℝ)+1)^(scaling 2 γ) + ((R:ℝ)+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧ ∀ (T : ℝ≥0) (a₀ : ℝ), 0 < a₀ → a₀ ≤ ((R-T:ℝ≥0):ℝ) →
      WindowMoments P X u R T q (K*(1+a₀^(-q/2)*(ν₀.toMeasure.real univ)^q)) := by
  obtain ⟨hp,hpred⟩ := SHEClosed.Actual.gaussian_predictable_window_mass_v20 hx (NNReal.coe_pos.mpr hR) hq1
  obtain ⟨hs,hsm⟩ := SHEClosed.Actual.gaussian_smoothed_window_mass_v20 hx (NNReal.coe_pos.mpr hR) hq1
  exact ⟨add_nonneg hp hs,fun T a₀ ha₀ haT =>
    combine_window_moments hp hs ha₀ haT (hpred a₀ ha₀) (hsm a₀ ha₀)⟩
end G04.Dual.Grid

namespace G04.Dual.Grid
open Smooth CompareBound
variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {r t : ℝ≥0} {γ q : ℝ} {b : Branch}

theorem actual_stable_dual_laplace_comparison_v20 {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < aIdx.val) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling aIdx.val γ) γ (jumpBound aIdx γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (jumpBound aIdx γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling aIdx.val γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling aIdx.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw aIdx.val (b.drift ε) W)
        (he : EvolutionOn Q G μ W aIdx.val ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J aIdx.val γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T aIdx.val v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ ζ in aliveEvent σ T, ∫ ω in B,
            Real.exp (-(∫ x, HeatStart.evolve (X r ω) a x ∂(V T ζ).toMeasure)) ∂P ∂Q)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-aIdx.val*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < r+t := lt_of_lt_of_le ht (le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ r))
  let Km := (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling aIdx.val γ) γ (jumpBound aIdx γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (jumpBound aIdx γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling aIdx.val γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling aIdx.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)))
  obtain ⟨hKm,hm⟩ := stable_uniform_window_moments_v20 (R:=r+t) hx hR
    ((branch_index_one_le b).trans hq.le) hqα
  have hg := gapConst_nonneg b hq
  refine ⟨mul_nonneg hg hKm,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    obtain ⟨hT,hTR,hRT,haR⟩ := restart_window (r:=r) ht ha hat
    have hr : r ≤ r+t-T := by rw [hRT]; exact le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ a)
    have ham : (a:ℝ) ≤ ((r+t-T:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr haR
    have hmom := hm T a (NNReal.coe_pos.mpr ha) ham
    have hK : 0 ≤ Km*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q) := by positivity
    have hi : Integrable f := f.continuous.integrable_of_hasCompactSupport hc
    have hfix := fun (h : ℝ) (hh : 0 < h) (hh1 : h < 1) => actual_stable_fixed_compare (R:=r+t) (h:=h) hx D hw he ho hT hTR hr hB hh hh1 hq hqα
    have hTV := SHEClosed.Actual.stable_shifted_variation_finite hx r ha
    have H := actual_comparison_from_fixed (B:=B) (stable_actual_pathData hx) hf hi hs hμ ho hT hTR ha hRT
      (F.le r B hB) hq hqα hK hmom hTV hfix
    dsimp only at H
    rw [initial_expectation_real (P:=P) (B:=B) _ ((hx.paths.adapted (r+t)).mono (F.le _) le_rfl) f hf,
      stateExpectation_real (P:=P) (Q:=Q) (B:=B) (A:=aliveEvent σ T) (X r) (V T) ((hx.paths.adapted r).mono (F.le _) le_rfl)
        ((ho.raw.adapted T).mono (G.le _) le_rfl) (NNReal.coe_pos.mpr ha)] at H
    rw [← ho.raw.index]
    convert H using 1 <;> ring
  · have H := SHEClosed.Actual.stable_shifted_tv hx r
    simpa only [ENNReal.toReal_zero,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H

theorem actual_gaussian_dual_laplace_comparison_v20 {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < 2) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (whiteBound γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling 2 γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw 2 (b.drift ε) W)
        (he : EvolutionOn Q G μ W 2 ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J 2 γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T 2 v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ ζ in aliveEvent σ T, ∫ ω in B,
            Real.exp (-(∫ x, HeatStart.evolve (X r ω) a x ∂(V T ζ).toMeasure)) ∂P ∂Q)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-2*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  have hR : 0 < r+t := lt_of_lt_of_le ht (le_add_of_nonneg_left (bot_le : (0:ℝ≥0) ≤ r))
  let Km := (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (whiteBound γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling 2 γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)))
  obtain ⟨hKm,hm⟩ := gaussian_uniform_window_moments_v20 (R:=r+t) hx hR
    ((branch_index_one_le b).trans hq.le)
  have hg := gapConst_nonneg b hq
  refine ⟨mul_nonneg hg hKm,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    obtain ⟨hT,hTR,hRT,haR⟩ := restart_window (r:=r) ht ha hat
    have hr : r ≤ r+t-T := by rw [hRT]; exact le_add_of_nonneg_right (bot_le : (0:ℝ≥0) ≤ a)
    have ham : (a:ℝ) ≤ ((r+t-T:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr haR
    have hmom := hm T a (NNReal.coe_pos.mpr ha) ham
    have hK : 0 ≤ Km*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q) := by positivity
    have hi : Integrable f := f.continuous.integrable_of_hasCompactSupport hc
    have hfix := fun (h : ℝ) (hh : 0 < h) (hh1 : h < 1) => actual_gaussian_fixed_compare (R:=r+t) (h:=h) hx D hw he ho hT hTR hr hB hh hh1 hq hqα
    have hTV := SHEClosed.Actual.gaussian_shifted_variation_finite hx r ha
    have H := actual_comparison_from_fixed (B:=B) (gaussian_actual_pathData hx) hf hi hs hμ ho hT hTR ha hRT
      (F.le r B hB) hq hqα hK hmom hTV hfix
    dsimp only at H
    rw [initial_expectation_real (P:=P) (B:=B) _ ((hx.paths.adapted (r+t)).mono (F.le _) le_rfl) f hf,
      stateExpectation_real (P:=P) (Q:=Q) (B:=B) (A:=aliveEvent σ T) (X r) (V T) ((hx.paths.adapted r).mono (F.le _) le_rfl)
        ((ho.raw.adapted T).mono (G.le _) le_rfl) (NNReal.coe_pos.mpr ha)] at H
    rw [← ho.raw.index]
    convert H using 1 <;> ring
  · have H := SHEClosed.Actual.gaussian_shifted_tv hx r
    simpa only [ENNReal.toReal_zero,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
end G04.Dual.Grid

#check @G04.Dual.Grid.actual_stable_dual_laplace_comparison_v20
#print axioms G04.Dual.Grid.actual_stable_dual_laplace_comparison_v20

#check @G04.Dual.Grid.actual_gaussian_dual_laplace_comparison_v20
#print axioms G04.Dual.Grid.actual_gaussian_dual_laplace_comparison_v20

namespace G04.Dual.Grid
open Smooth CompareBound
variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {r t : ℝ≥0} {γ q : ℝ} {b : Branch}

theorem actual_stable_dual_laplace_product_v20 {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < aIdx.val) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling aIdx.val γ) γ (jumpBound aIdx γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (jumpBound aIdx γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling aIdx.val γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling aIdx.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw aIdx.val (b.drift ε) W)
        (he : EvolutionOn Q G μ W aIdx.val ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J aIdx.val γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T aIdx.val v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-aIdx.val*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hK,H,hTV⟩ := actual_stable_dual_laplace_comparison_v20 (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨hK,?_,hTV⟩
  intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
  have hA : MeasurableSet (aliveEvent σ T) := CompareBound.alive_measurableSet ho.stop
  have hV : Measurable (Lock.hold V σ T T) :=
    ((Lock.adapted ho.stop ho.raw.adapted ho.raw.paths T) T).mono (G.le _) le_rfl
  have hh := H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  dsimp only at hh
  rw [held_terminal_read (B:=B) (P:=P) (Q:=Q) (X r) V a hA,
    product_terminal_read (P:=P) (Q:=Q) (A:=aliveEvent σ T) (B:=B) (X r) (Lock.hold V σ T T)
      ((hx.paths.adapted r).mono (F.le _) le_rfl) hV (F.le r B hB) hA (NNReal.coe_pos.mpr ha)] at hh
  exact hh

theorem actual_gaussian_dual_laplace_product_v20 {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < 2) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (whiteBound γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling 2 γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw 2 (b.drift ε) W)
        (he : EvolutionOn Q G μ W 2 ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J 2 γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T 2 v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-2*γ)*C +
            ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal) ∧
      Tendsto (fun a : ℝ≥0 => (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hK,H,hTV⟩ := actual_gaussian_dual_laplace_comparison_v20 (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨hK,?_,hTV⟩
  intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
  have hA : MeasurableSet (aliveEvent σ T) := CompareBound.alive_measurableSet ho.stop
  have hV : Measurable (Lock.hold V σ T T) :=
    ((Lock.adapted ho.stop ho.raw.adapted ho.raw.paths T) T).mono (G.le _) le_rfl
  have hh := H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  dsimp only at hh
  rw [held_terminal_read (B:=B) (P:=P) (Q:=Q) (X r) V a hA,
    product_terminal_read (P:=P) (Q:=Q) (A:=aliveEvent σ T) (B:=B) (X r) (Lock.hold V σ T T)
      ((hx.paths.adapted r).mono (F.le _) le_rfl) hV (F.le r B hB) hA (NNReal.coe_pos.mpr ha)] at hh
  exact hh

end G04.Dual.Grid

#check @G04.Dual.Grid.actual_stable_dual_laplace_product_v20
#print axioms G04.Dual.Grid.actual_stable_dual_laplace_product_v20

#check @G04.Dual.Grid.actual_gaussian_dual_laplace_product_v20
#print axioms G04.Dual.Grid.actual_gaussian_dual_laplace_product_v20

namespace G04.Dual.Grid
open Smooth CompareBound
variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete Q] [G.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    {r t : ℝ≥0} {γ q : ℝ} {b : Branch}

theorem actual_stable_dual_laplace_manuscript_v20 {aIdx : Stable.Index} {N : Stable.MarkedPRM aIdx P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < aIdx.val) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling aIdx.val γ) γ (jumpBound aIdx γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (jumpBound aIdx γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling aIdx.val γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling aIdx.val γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw aIdx.val (b.drift ε) W)
        (he : EvolutionOn Q G μ W aIdx.val ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J aIdx.val γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T aIdx.val v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-aIdx.val*γ)*C +
            ‖f‖*(∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P)) ∧
      Tendsto (fun a : ℝ≥0 => (∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hK,H,hTV⟩ := actual_stable_dual_laplace_product_v20 (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨hK,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    rw [← stable_shifted_TV_real (r:=r) hx ha]
    exact H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  · apply hTV.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact stable_shifted_TV_real (r:=r) hx ha

theorem actual_gaussian_dual_laplace_manuscript_v20 {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) (ht : 0 < t) (hq : b.index < q) (hqα : q < 2) :
    let K := b.gapConst q * (((2*(predictCMass 0 ((r+t:ℝ≥0):ℝ) (scaling 2 γ) γ (whiteBound γ q)))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q)) + ((2*(1 + (whiteBound γ q)*((((r+t:ℝ≥0):ℝ)+1)^(scaling 2 γ) + (((r+t:ℝ≥0):ℝ)+1)^((scaling 2 γ)*(1-γ)))))^q*(1+((Real.sqrt (2*Real.pi))⁻¹)^q))); 0 ≤ K ∧
      (∀ (a : ℝ≥0) (ha : 0 < a) (hat : a < t)
        (B : Set Ω) (hB : MeasurableSet[F r] B)
        (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
        (hc : HasCompactSupport f) (μ : Iterate.Space)
        (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
        (D : Driving Q G b) (ε L C : ℝ) (W : Iterate.Family)
        (V : Paths.Process E) (v : Paths.Field E) (η : E → WithTop ℝ≥0) (J : E → List Hit)
        (hw : GlobalLaw 2 (b.drift ε) W)
        (he : EvolutionOn Q G μ W 2 ε L C (t-a) V v η J b D)
        (ho : Outcome Q G f μ V v η J 2 γ b ε L C (t-a)),
        let T := t-a
        let σ := first η T 2 v C
        |(∫ ω in B, Real.exp (-(∫ x, f x ∂(X (r+t) ω).toMeasure)) ∂P) -
          (∫ z, (aliveEvent σ T ×ˢ B).indicator
              (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X r z.2) a x ∂(Lock.hold V σ T T z.1).toMeasure))) z ∂Q.prod P)| ≤
          Q.real {ζ | σ ζ ≤ T} + K*(1+(a:ℝ)^(-q/2)*(ν₀.toMeasure.real univ)^q)*ε^(q-2*γ)*C +
            ‖f‖*(∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P)) ∧
      Tendsto (fun a : ℝ≥0 => (∫ ω, (SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a).toReal ∂P))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hK,H,hTV⟩ := actual_gaussian_dual_laplace_product_v20 (Q:=Q) (G:=G)
    (r:=r) hx ht hq hqα
  refine ⟨hK,?_,?_⟩
  · intro a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho T σ
    rw [← gaussian_shifted_TV_real (r:=r) hx ha]
    exact H a ha hat B hB f hf hs hc μ hμ D ε L C W V v η J hw he ho
  · apply hTV.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact gaussian_shifted_TV_real (r:=r) hx ha

end G04.Dual.Grid

#check @G04.Dual.Grid.actual_stable_dual_laplace_manuscript_v20
#print axioms G04.Dual.Grid.actual_stable_dual_laplace_manuscript_v20

#check @G04.Dual.Grid.actual_gaussian_dual_laplace_manuscript_v20
#print axioms G04.Dual.Grid.actual_gaussian_dual_laplace_manuscript_v20

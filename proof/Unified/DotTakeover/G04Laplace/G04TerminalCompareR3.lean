import Unified.DotTakeover.G04Laplace.G04EndpointLimitsR5
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1400000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {v : Paths.Field E} {η σ : E → WithTop ℝ≥0} {T r a : ℝ≥0}
    {B : Set Ω} {α γ ε L C : ℝ} {b : Branch} {J : E → List Hit} {μ : FiniteMeasure ℝ}
    {ν₀ : FiniteMeasure ℝ}

theorem laplacePair_shift_bound (ν ξ M : FiniteMeasure ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    let E := ∫⁻ x, ENNReal.ofReal |HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x| ∂M.toMeasure
    laplacePair h ν M ≤ laplacePair (h+a) ξ M+E ∧
    laplacePair (h+a) ξ M ≤ laplacePair h ν M+E := by
  intro E
  have hha : 0 < h+a := by positivity
  have hi : Integrable (HeatStart.evolve ν h) M.toMeasure := (test ν h hh).integrable (μ:=M.toMeasure)
  have hj : Integrable (HeatStart.evolve ξ (h+a)) M.toMeasure := (test ξ (h+a) hha).integrable (μ:=M.toMeasure)
  have hdiff : |pair h ν M-pair (h+a) ξ M| ≤ ∫ x, |HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x| ∂M.toMeasure := by
    rw [pair_symm hh,pair_symm hha,pair,pair,← integral_sub hi hj]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f:=fun x => HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x) (μ:=M.toMeasure)
  have hL := (exp_neg_lipschitz (pair_nonneg h ν M) (pair_nonneg (h+a) ξ M)).trans hdiff
  have h₁ : Real.exp (-pair h ν M) ≤ Real.exp (-pair (h+a) ξ M) +
      (∫ x, |HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x| ∂M.toMeasure) := by linarith [le_abs_self (Real.exp (-pair h ν M)-Real.exp (-pair (h+a) ξ M))]
  have h₂ : Real.exp (-pair (h+a) ξ M) ≤ Real.exp (-pair h ν M) +
      (∫ x, |HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x| ∂M.toMeasure) := by linarith [neg_le_abs (Real.exp (-pair h ν M)-Real.exp (-pair (h+a) ξ M))]
  have he : E = ENNReal.ofReal (∫ x, |HeatStart.evolve ν h x-HeatStart.evolve ξ (h+a) x| ∂M.toMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (hi.sub hj).abs (ae_of_all _ fun _ => abs_nonneg _)).symm
  rw [he]
  unfold laplacePair
  exact ⟨(ENNReal.ofReal_le_ofReal h₁).trans_eq (ENNReal.ofReal_add (Real.exp_nonneg _) (integral_nonneg fun _ => abs_nonneg _)),
    (ENNReal.ofReal_le_ofReal h₂).trans_eq (ENNReal.ofReal_add (Real.exp_nonneg _) (integral_nonneg fun _ => abs_nonneg _))⟩

theorem stateExpectation_le_error (X₀ X₁ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ)
    (hX₀ : Measurable X₀) (hX₁ : Measurable X₁) (hV₀ : Measurable V₀)
    (A : Set E) (h k : ℝ) (err : Ω → E → ℝ≥0∞)
    (hle : ∀ ω ζ, laplacePair h (X₀ ω) (V₀ ζ) ≤ laplacePair k (X₁ ω) (V₀ ζ)+err ω ζ) :
    stateExpectation P Q B A h X₀ V₀ ≤ stateExpectation P Q B A k X₁ V₀+
      (∫⁻ ω in B, ∫⁻ ζ in A, err ω ζ ∂Q ∂P) := by
  rw [stateExpectation_swap _ _ hX₀ hV₀,stateExpectation_swap _ _ hX₁ hV₀]
  have he (ω : Ω) :
      (∫⁻ ζ in A, laplacePair k (X₁ ω) (V₀ ζ)+err ω ζ ∂Q) =
        (∫⁻ ζ in A, laplacePair k (X₁ ω) (V₀ ζ) ∂Q)+(∫⁻ ζ in A, err ω ζ ∂Q) := by
    exact lintegral_add_left ((laplace_read_joint_meas X₁ V₀ hX₁ hV₀ k).comp measurable_prodMk_right) _
  have hm : Measurable (fun ω => ∫⁻ ζ in A, laplacePair k (X₁ ω) (V₀ ζ) ∂Q) :=
    ((laplace_read_joint_meas X₁ V₀ hX₁ hV₀ k).comp measurable_swap).lintegral_prod_right' (ν:=Q.restrict A)
  calc
    _ ≤ ∫⁻ ω in B, ∫⁻ ζ in A, laplacePair k (X₁ ω) (V₀ ζ)+err ω ζ ∂Q ∂P :=
      lintegral_mono fun ω => lintegral_mono (hle ω)
    _ = _ := by simp_rw [he]; exact lintegral_add_left hm _

theorem actual_terminal_TV_compare (path : Paths.PathData P F α ν₀ X u)
    {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ho : Outcome Q G f μ V v η J α γ b ε L C T) (ha : 0 < a) {h : ℝ} (hh : 0 < h) :
    let σ := first η T α v C
    let A := stateExpectation P Q B (aliveEvent σ T) h (X (r+a)) (V T)
    let A' := stateExpectation P Q B (aliveEvent σ T) (h+(a:ℝ)) (X r) (V T)
    let D := ENNReal.ofReal ‖f‖ * (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P)
    A ≤ A'+D ∧ A' ≤ A+D := by
  intro σ A A' D
  let g (ω : Ω) (x : ℝ) := ENNReal.ofReal |HeatStart.evolve (X (r+a) ω) h x-
      HeatStart.evolve (X r ω) (h+(a:ℝ)) x|
  let E (ω : Ω) (ζ : E) := ∫⁻ x, g ω x ∂(V T ζ).toMeasure
  have hX₀ := (path.adapted (r+a)).mono (F.le _) le_rfl
  have hX₁ := (path.adapted r).mono (F.le _) le_rfl
  have hV₀ := (ho.raw.adapted T).mono (G.le _) le_rfl
  have hg (ω : Ω) : Measurable (g ω) := by
    have h1 := (Mild.evolve_bounded (X (r+a) ω) hh).1.measurable
    have h2 := (Mild.evolve_bounded (X r ω) (show 0 < h+(a:ℝ) by positivity)).1.measurable
    exact (continuous_abs.measurable.comp (h1.sub h2)).ennreal_ofReal
  have hErr : (∫⁻ ω in B, ∫⁻ ζ in aliveEvent σ T, E ω ζ ∂Q ∂P) ≤ D := by
    calc
      _ ≤ ∫⁻ ω, ∫⁻ ζ in aliveEvent σ T, E ω ζ ∂Q ∂P := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ ω, ENNReal.ofReal ‖f‖ * (∫⁻ x, g ω x ∂volume) ∂P :=
        lintegral_mono fun ω => raw_alive_lintegral_bound hf hs hμ ho (g ω) (hg ω)
      _ ≤ ∫⁻ ω, ENNReal.ofReal ‖f‖ *
          SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P := by
        apply lintegral_mono_ae
        filter_upwards [heat_TV_contraction path ha hh] with ω hω
        gcongr
      _ = D := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h₁ := stateExpectation_le_error (P:=P) (Q:=Q) (B:=B) (X (r+a)) (X r) (V T)
    hX₀ hX₁ hV₀ (aliveEvent σ T) h (h+(a:ℝ)) E
    (fun ω ζ => (laplacePair_shift_bound (X (r+a) ω) (X r ω) (V T ζ) hh (NNReal.coe_pos.mpr ha)).1)
  have h₂ := stateExpectation_le_error (P:=P) (Q:=Q) (B:=B) (X r) (X (r+a)) (V T)
    hX₁ hX₀ hV₀ (aliveEvent σ T) (h+(a:ℝ)) h E
    (fun ω ζ => (laplacePair_shift_bound (X (r+a) ω) (X r ω) (V T ζ) hh (NNReal.coe_pos.mpr ha)).2)
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.laplacePair_shift_bound
#print axioms G04.Dual.Grid.stateExpectation_le_error
#print axioms G04.Dual.Grid.actual_terminal_TV_compare

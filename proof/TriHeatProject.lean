import TriHeatBudget

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Conditional (outside)
open scoped InnerProductSpace

def residual (T : ℕ) (a γ : ℝ) (μ ν : FiniteMeasure ℝ) (r : ℝ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  factor a * (heatRadius T * tail T a γ μ ν r + ε * ceiling T a γ μ ν)

theorem residual_zero (h : RootAux.Admissible a γ) (T : ℕ) (μ ν : FiniteMeasure ℝ) :
    Tendsto (fun r => residual T a γ μ ν r (ENNReal.ofReal (1/r))) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  have h₁ := ENNReal.Tendsto.const_mul (a:=heatRadius T) (tail_zero h T μ ν)
    (.inr (ClockRoot.radius_fin T))
  have h₂ := ENNReal.Tendsto.mul_const (b:=ceiling T a γ μ ν) he (.inr (ceiling_fin h T μ ν))
  have h₃ := ENNReal.Tendsto.const_mul (a:=factor a) (h₁.add h₂) (.inr (factor_fin a))
  simpa only [residual,Function.comp_def,mul_zero,zero_mul,add_zero] using h₃

theorem projected (s : SchemePath d .power γ μ Z u) (hk : 0 < k)
    (hv : Paths.PredictableField F.predictable v) (mild : MildAt b h k T ν u v N)
    {A : Operator} {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) (hA : small T A r ε) :
    (∫⁻ ω, ‖A (N T ω)‖ₑ ∂P) ≤ residual T a γ μ ν r ε := by
  have hp := pred_amp h k (Group02.RegDensity.pred s) hv
  have ha := zero_lt_one.trans h.lower
  have hf : ∀ᵐ ω ∂P, Tail.clock a 0 T (Conv.integrand T 1 (amp h k u v)) ω ≠ ∞ := by
    refine ae_of_all _ fun ω => Conv.integrand_clock hp ha ?_
    rw [mul_one]
    exact ne_top_of_le_ne_top (cap_finite h k T) (cap_clock h hk T u v ω)
  refine (projected_moment ha (Conv.integrand_pred hp T 1) hf mild.stochastic A hA.1).trans
    (mul_le_mul_right ((lintegral_mono (split_clock h.lower hp he hA)).trans ?_) _)
  rw [lintegral_add_left ((partRoot_meas hp T a _).const_mul (heatRadius T)),
    lintegral_const_mul' _ _ (ClockRoot.radius_fin T),lintegral_const_mul' _ _ he]
  exact add_le_add (mul_le_mul_right (tail_bound s hk hv mild r) _)
    (mul_le_mul_right (le_trans le_add_self (uniform_energy s hk hv mild)) _)

theorem noise_bound (s : SchemePath d .power γ μ Z u) (hk : 0 < k)
    (hv : Paths.PredictableField F.predictable v) (mild : MildAt b h k T ν u v N) :
    (∫⁻ ω, ‖N T ω‖ₑ ∂P) ≤ rate T a * ceiling T a γ μ ν := by
  have hp := pred_amp h k (Group02.RegDensity.pred s) hv
  rw [rate,mul_assoc]
  exact (first_moment (Conv.integrand_pred hp T 1) mild.stochastic).trans
    (mul_le_mul_right ((noise_expected (zero_lt_one.trans h.lower) hp P T).trans
      (mul_le_mul_right (le_trans le_add_self (uniform_energy s hk hv mild)) _)) _)

variable {V : ℕ → Paths.Field Ω} {J : ℕ → ℝ≥0 → Ω → Conv.Space}

/-- Orthogonal residuals for the actual normalized white or all-mark integral,
simultaneously for every stage and every tolerance. -/
theorem project_noise (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (j : ∀ i, MildAt b h (i+1) T ν u (V i) (J i)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (U : Submodule ℝ Conv.Space) (_ : FiniteDimensional ℝ U), ∀ i,
      (∫⁻ ω, ‖Uᗮ.starProjection (J i T ω)‖ₑ ∂P) ≤ ε := by
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp (residual_zero h T μ ν) ε hε)).exists
  obtain ⟨U,hu,hU⟩ := finite_atoms T r (1/r) (by positivity)
  exact ⟨U,hu,fun i => (projected s (Nat.succ_pos i) (q i).predictable (j i)
    ENNReal.ofReal_ne_top hU).trans hb⟩

theorem noise_tight (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V)
    (j : ∀ i, MildAt b h (i+1) T ν u (V i) (J i)) :
    TightRV (fun _ : ℕ => P) (fun i => J i T) := by
  apply tight_from_errors (Ω:=fun _ => Ω) (P:=fun _ => P) (Y:=fun i => J i T)
    (fun i => ((ClockRoot.adapted (j i).stochastic) T).mono (F.le T) le_rfl)
    (ENNReal.mul_ne_top (rate_fin T a) (ceiling_fin h T μ ν))
    (fun i => noise_bound s (Nat.succ_pos i) (q i).predictable (j i))
  exact project_noise s q j

theorem rep_eq (hu : Paths.PredictableField F.predictable u)
    (st : Stage b h k ν u v) (hk : 0 < k) (mild : MildAt b h k T ν u v N) :
    ∀ᵐ ω ∂P, X T v ω = initial T ν + restrictH T (N T ω) := by
  filter_upwards [X_ae T st.predictable (st.represented hu hk),mild.mild] with ω hw hm
  apply Lp.ext
  refine (hw.trans hm).trans ?_
  have he := (Lp.coeFn_add (Conv.init T ν) (N T ω)).filter_mono
    (ae_mono (le_plane T))
  exact he.trans (((restrictH_ae T (Conv.init T ν)).add (restrictH_ae T (N T ω))).symm.trans
      (Lp.coeFn_add _ _).symm)

theorem tight_H (s : SchemePath d .power γ μ Z u) (q : Approx b h ν u V) (T : ℕ) :
    TightRV (fun _ : ℕ => P) (fun i => X T (V i)) := by
  choose J j using fun i => (q i).solves T
  have ht := (noise_tight s q j).image ((continuous_const (y:=initial T ν)).add (continuous_restrictH T))
  intro ε hε
  obtain ⟨K,hK,hb⟩ := ht ε hε
  refine ⟨K,hK,fun i => le_trans (measure_mono_ae ?_) (hb i)⟩
  filter_upwards [rep_eq (Group02.RegDensity.pred s) (q i) (Nat.succ_pos i) (j i)] with ω he
  intro h1 h2
  exact h1 ((congrArg (fun y => y ∈ K) he).mpr h2)

end SHEUnified.TriHeat
end

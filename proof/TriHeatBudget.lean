import TriHeatMean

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
open SHEClosed.Actual.PathSpace (path path_meas)
open SHEClosed.Actual.Limit (represents)

def ceiling (T : ℕ) (a γ : ℝ) (μ ν : FiniteMeasure ℝ) : ℝ≥0∞ :=
  RootAux.budget a γ (startMass T μ + startMass T ν) (rate T a)
    (ClockRoot.constant T a γ μ.mass + heatRadius T * ν.toMeasure univ)

theorem ceiling_fin (h : RootAux.Admissible a γ) (T : ℕ) (μ ν : FiniteMeasure ℝ) :
    ceiling T a γ μ ν ≠ ∞ :=
  RootAux.budget_finite h (ENNReal.add_ne_top.mpr ⟨startMass_fin T μ, startMass_fin T ν⟩)
    (rate_fin T a) (ENNReal.add_ne_top.mpr ⟨constant_fin h T μ.mass,
      ENNReal.mul_ne_top (ClockRoot.radius_fin T) (measure_ne_top _ _)⟩)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem energy_sum (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (P : Measure Ω) (T : ℕ) :
    Energy P T (u + v) ≤ Energy P T u + Energy P T v := by
  have hm : Measurable (fullNorm T u) :=
    ((read_meas hu).pow_const (2:ℝ)).lintegral_prod_right'.pow_const (1/2:ℝ)
  rw [Energy,Energy,Energy,← lintegral_add_left hm]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← norm_two (pred_sum hu hv), ← norm_two hu, ← norm_two hv]
  exact eLpNorm_add_le (f:=realField u ω) (g:=realField v ω) (by norm_num)

theorem pair_mass (s : SchemePath d .power γ μ Z u)
    (hv : Paths.PredictableField F.predictable v) (hm : Mean P T ν v)
    (S : Set (ℝ × ℝ)) :
    (∫⁻ ω, ∫⁻ z in S, ClockRoot.read (u + v) ω z ∂Clock.spaceTime T ∂P) =
      (∫⁻ z in S, heat μ z ∂Clock.spaceTime T) + ∫⁻ z in S, heat ν z ∂Clock.spaceTime T := by
  have hu := Group02.RegDensity.pred s
  have e (ω : Ω) : ClockRoot.read (u + v) ω = ClockRoot.read u ω + ClockRoot.read v ω := by
    funext p
    simp only [ClockRoot.read,Pi.add_apply,ENNReal.coe_add]
  have me (ω : Ω) : Measurable (ClockRoot.read u ω) :=
    (read_meas hu).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have ma : Measurable (fun ω => ∫⁻ z in S, ClockRoot.read u ω z ∂Clock.spaceTime T) :=
    (read_meas hu).lintegral_prod_right
  simp_rw [e,Pi.add_apply,lintegral_add_left (me _)]
  rw [lintegral_add_left ma,mean_restricted hv hm]
  exact congrArg (· + ∫⁻ z in S, heat ν z ∂Clock.spaceTime T) (restricted_mean s T S)

/-- A single bound for all k≥1. The first use of the cap establishes finiteness
before the sublinear absorption. The estimate that remains contains no cap or slope. -/
theorem uniform_energy (s : SchemePath d .power γ μ Z u)
    (hk : 0 < k) (hv : Paths.PredictableField F.predictable v)
    (mild : MildAt b h k T ν u v N) :
    (Energy P T u + Energy P T v) + Root P T a (amp h k u v) ≤ ceiling T a γ μ ν := by
  have hu := Group02.RegDensity.pred s
  have h0 : Energy P T u ≤ ClockRoot.constant T a γ μ.mass :=
    le_trans le_self_add (field_moments s le_rfl T)
  have h1 := energy_le hu hv mild
  have h2 := add_le_add h0 h1
  rw [← add_assoc] at h2
  have hfin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨constant_fin h T μ.mass,ENNReal.mul_ne_top
      (ClockRoot.radius_fin T) (measure_ne_top _ _)⟩,ENNReal.mul_ne_top (rate_fin T a)
      (root_finite (P:=P) h hk T u v)⟩) h2
  have hm := stage_mean hk hu hv mild
  have hi := triangular_strip_interpolation (P:=P) h k T hu hv univ
  rw [pair_mass s hv hm] at hi
  simp only [partRoot,Measure.restrict_univ,heat_total] at hi
  refine RootAux.close h (ENNReal.add_ne_top.mpr ⟨startMass_fin T μ,startMass_fin T ν⟩)
    (rate_fin T a) hfin h2 ?_
  exact hi.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (energy_sum hu hv P T)
    (RootAux.exponents h).2.1) _)

def tail (T : ℕ) (a γ : ℝ) (μ ν : FiniteMeasure ℝ) (r : ℝ) : ℝ≥0∞ :=
  (heatTail T μ r + heatTail T ν r) ^ RootAux.expL a γ *
    ceiling T a γ μ ν ^ RootAux.expH a γ

theorem tail_zero (h : RootAux.Admissible a γ) (T : ℕ) (μ ν : FiniteMeasure ℝ) :
    Tendsto (tail T a γ μ ν) atTop (𝓝 0) := by
  have ha := (one_tail T μ).add (one_tail T ν)
  rw [zero_add] at ha
  obtain ⟨hl,hh,_⟩ := RootAux.exponents h
  have hb := (ENNReal.continuous_rpow_const (y:=RootAux.expL a γ)).continuousAt.tendsto.comp ha
  have hc := ENNReal.Tendsto.mul_const (b:=ceiling T a γ μ ν ^ RootAux.expH a γ) hb
    (.inr (ENNReal.rpow_ne_top_of_nonneg hh (ceiling_fin h T μ ν)))
  unfold tail
  simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos hl,zero_mul] using hc

theorem tail_bound (s : SchemePath d .power γ μ Z u)
    (hk : 0 < k) (hv : Paths.PredictableField F.predictable v)
    (mild : MildAt b h k T ν u v N) (r : ℝ) :
    (∫⁻ ω, partRoot T a (amp h k u v) (outside r) ω ∂P) ≤ tail T a γ μ ν r := by
  have hu := Group02.RegDensity.pred s
  have hm := stage_mean hk hu hv mild
  have hi := triangular_strip_interpolation (P:=P) h k T hu hv (outside r)
  rw [pair_mass s hv hm] at hi
  exact hi.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
    ((energy_sum hu hv P T).trans (le_trans le_self_add (uniform_energy s hk hv mild)))
      (RootAux.exponents h).2.1) _)

/-- There is a single predictable field at all integer horizons. The input
carries neither a mean identity nor a moment or compactness assertion. -/
structure Stage (b : Driver P F a) (h : RootAux.Admissible a γ) (k : ℕ)
    (ν : FiniteMeasure ℝ) (u v : Paths.Field Ω) : Prop where
  predictable : Paths.PredictableField F.predictable v
  solves : ∀ T : ℕ, ∃ N, MildAt b h k T ν u v N

def Approx (b : Driver P F a) (h : RootAux.Admissible a γ) (ν : FiniteMeasure ℝ)
    (u : Paths.Field Ω) (v : ℕ → Paths.Field Ω) : Prop :=
  ∀ i, Stage b h (i+1) ν u (v i)

theorem Stage.mean (hu : Paths.PredictableField F.predictable u) (hk : 0 < k)
    (st : Stage b h k ν u v) (T : ℕ) : Mean P T ν v := by
  obtain ⟨N,mild⟩ := st.solves T
  exact stage_mean hk hu st.predictable mild

theorem Stage.represented (hu : Paths.PredictableField F.predictable u) (hk : 0 < k)
    (st : Stage b h k ν u v) :
    represents P SHEClosed.Actual.PathSpace.read (path v) v := by
  have hv := st.predictable
  have h1 (n : ℕ) : ∀ᵐ ω ∂P, ClockRoot.mass n v ω < ∞ := by
    have hf := mean_restricted hv (st.mean hu hk n) univ
    simp only [Measure.restrict_univ] at hf
    have hm : Measurable (ClockRoot.mass n v) := (read_meas hv).lintegral_prod_right
    exact ae_lt_top hm (hf.trans_ne (heat_total_fin n ν))
  have h2 (n : ℕ) : ∀ᵐ ω ∂P, MemLp (realField v ω) 2 (Clock.spaceTime n) := by
    obtain ⟨N,mild⟩ := st.solves n
    filter_upwards [mild.mild] with ω hω
    exact ((Lp.memLp (U n ν N ω)).mono_measure (le_plane n)).ae_eq hω.symm
  apply SHEClosed.Actual.PathSpace.path_rep
  filter_upwards [ae_all_iff.mpr h1,ae_all_iff.mpr h2] with ω hω hω'
  refine ⟨(SHEClosed.Weighted.field_measurable F hv).comp
    (f:=fun z : ℝ × ℝ => (ω,z)) (measurable_const.prodMk measurable_id),?_,hω'⟩
  intro n
  apply memLp_one_iff_integrable.mpr
  change Integrable (realField v ω) (Clock.spaceTime n)
  refine ⟨(realField_meas hv ω).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm,← eLpNorm_one_eq_lintegral_eNorm
    (realField_meas hv ω).aestronglyMeasurable,norm_one hv]
  exact hω n

end SHEUnified.TriHeat
end

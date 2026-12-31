import Group07.Projection
import Group07.Energy
import Group07.RealField

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace Unified.Group07
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {γ t : ℝ}

section DirectProjection
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ν : Measure Plane} [SFinite ν] {F : Filtration ℝ≥0 m}
  {v : Paths.Field Ω} {N : Set Plane → Ω → ℕ}

theorem simple_count_project (A : H T →L[ℝ] H T)
    {G : Lp (H T) 2 (P.prod ν)} {U : Lp (H T) 2 P}
    (hs : SimpleCount P ν T k N G U) :
    SimpleCount P ν T k N (A.compLpL 2 (P.prod ν) G) (A.compLpL 2 P U) := by
  induction hs with
  | zero =>
    rw [map_zero,map_zero]
    exact SimpleCount.zero
  | @add G J U Z B S _ ms fs free input ind meas r rate law output ih =>
    obtain ⟨cf,ci,cd,co⟩ := projected_cell A (ξ:=fun ω => ((N S ω:ℝ)-r)/k)
      free input ind output
    rw [map_add]
    exact SimpleCount.add (B:=A.compLp B) (Z:=A.compLp Z) ih ms fs cf ci cd meas rate law co

variable [IsProbabilityMeasure P] (μ : FiniteMeasure ℝ) (b : Scheme 2)
    (hk : 0 < k) (h₂ : Admissible 2 γ)

theorem direct_projected_energy (A : H T →L[ℝ] H T)
    (hp : Paths.PredictableField F.predictable v)
    (hs : CountEquation P N μ b hk γ v T) :
    (∫⁻ ω, ‖A (X T v ω - deterministic T μ hk)‖ₑ^2 ∂P) ≤
      2 * ∫⁻ ω, costInt A b γ k v ω ∂P := by
  obtain ⟨G,J,Z,hG,hstep,hJ,hy⟩ := hs
  have iso (j) : ‖A.compLp (Z j)‖^2 = 2 * ‖A.compLp (J j)‖^2 :=
    (cells_moments (of_countSum hk (simple_count_sum hk (simple_count_project A (hstep j))))).2
  refine (projected_closure A iso hJ hy).trans_eq (congrArg (fun x : ℝ≥0∞ => 2*x) ?_)
  let f : Ω × Plane → ℝ≥0∞ := fun p => ‖amp A b γ k v p.1 p.2‖ₑ ^ (2:ℝ)
  have hm : Measurable f := (amp_meas A b γ k hp).eNorm.pow_const (2:ℝ)
  rw [projected_l2]
  refine Eq.trans ?_ (lintegral_prod (μ:=P) (ν:=Clock.spaceTime T) f hm.aemeasurable)
  apply lintegral_congr_ae
  filter_upwards [hG] with p hw
  change ‖A (G p)‖ₑ^2 = ‖amp A b γ k v p.1 p.2‖ₑ ^ (2:ℝ)
  rw [hw,map_smul,← ofReal_norm,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,
    mul_comm,amp,Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
  norm_num

/- Retain the square bound before the last L1 step of direct_uniform. -/
include h₂ in
theorem direct_square [F.IsComplete P] (hT : 0 < T) (hn : 2 ≤ k)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : CountEquation P N μ b hk γ v T) :
    (∀ᵐ z ∂Clock.spaceTime T, (∫⁻ ω, V v ω z ∂P) =
      Conditional.heat μ (z.1 + 1/(k:ℝ)) z.2) ∧
    (∫⁻ ω, (normP (Clock.spaceTime T) 2 (V v) ω)^2 ∂P) ≤ nativeBound T μ γ := by
  obtain ⟨U,hu,hex,hiso⟩ := direct_limit μ b hk hp hv hs
  have hu' : (fun ω => ‖U ω‖ₑ) =ᵐ[P] normP (Clock.spaceTime T) 2 (V v) := by
    filter_upwards [hu,normP_eq T hp (path_rep hv)] with ω hw hw'
    exact (congrArg (fun x : H T => ‖x‖ₑ) hw).trans hw'
  have heat := expected_mean μ hk T hp (path_rep hv) hex
  have hmass : (∫⁻ ω, mass (Clock.spaceTime T) (V v) ω ∂P) = startMass T μ := by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact heat_mass μ (by exact_mod_cast hT) hn
  have hl : 0 < 2-2*γ := by linarith [h₂.sub]
  have hh : 0 ≤ 2*γ-1 := by linarith [h₂.low]
  have hm : Measurable (mass (Clock.spaceTime T) (V v)) := (V_meas hp).lintegral_prod_right'
  have hsq : (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) ≤
      Tight.radius T ^ 2 * startMass T μ ^ (2-2*γ) * (‖U‖ₑ^2) ^ (2*γ-1) := by
    have hf : Tight.radius T ^ 2 ≠ ∞ := ENNReal.pow_ne_top (radius_fin T)
    have hi := product_powers P hm ((Lp.stronglyMeasurable U).measurable.eNorm.pow_const (2:ℕ))
      hl hh (by ring)
    rw [hmass,← sq_Lp] at hi
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hi _)
    rw [← lintegral_const_mul' _ _ hf]
    apply lintegral_mono_ae
    filter_upwards [hu'] with ω hw
    change ‖U ω‖ₑ = _ at hw
    rw [hw]
    exact cost_sq b h₂ hp ω
  refine ⟨heat, ?_⟩
  have eq : (∫⁻ ω, (normP (Clock.spaceTime T) 2 (V v) ω)^2 ∂P) = ‖U‖ₑ^2 := by
    rw [sq_Lp]
    apply lintegral_congr_ae
    filter_upwards [hu'] with ω he
    exact congrArg (fun x : ℝ≥0∞ => x^2) he.symm
  rw [eq]
  unfold nativeBound
  refine le_trans ?_ le_add_self
  refine absorb_sq (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (radius_fin T) (measure_ne_top _ _)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (radius_fin T))
      (ENNReal.rpow_ne_top_of_nonneg hl.le (startMass_fin T μ)))) hh (by linarith [h₂.sub]) ?_
  refine hiso.trans ?_
  exact add_le_add (pow_le_pow_left (deterministic_bound T μ hk) 2)
    ((mul_le_mul_right hsq 2).trans_eq (mul_assoc _ _ _).symm)

include h₂ in
theorem direct_projection_error [F.IsComplete P] (hT : 0 < T) (hn : 2 ≤ k)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : CountEquation P N μ b hk γ v T)
    {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) {A : H T →L[ℝ] H T}
    (hA : LocalBound A r ε) :
    (∫⁻ ω, ‖A (X T v ω)‖ₑ ∂P) ≤ directBound (Tight.radius T) (μ.toMeasure univ)
      (nativeBound T μ γ) (startMass T μ) (2-2*γ) (2*γ-1)
      (tailMass T μ r) (startTail μ r) ε := by
  obtain ⟨heat, sq⟩ := direct_square μ b hk h₂ hT hn hp hv hs
  have hl : 0 < 2-2*γ := by linarith [h₂.sub]
  have hh : 0 ≤ 2*γ-1 := by linarith [h₂.low]
  have cs (S : Set Plane) {z : ℝ≥0∞}
      (hz : (∫⁻ ω, mass ((Clock.spaceTime T).restrict S) (V v) ω ∂P) ≤ z) :
      (∫⁻ ω, normP ((Clock.spaceTime T).restrict S) 2 (coef b γ k v) ω ^ 2 ∂P)
        ≤ z^(2-2*γ) * nativeBound T μ γ ^ (2*γ-1) := by
    have hx : Measurable (mass ((Clock.spaceTime T).restrict S) (V v)) :=
      (V_meas hp).lintegral_prod_right'
    have hy : Measurable (fun ω => normP (Clock.spaceTime T) 2 (V v) ω ^ 2) :=
      (((V_meas hp).pow_const (2:ℝ)).lintegral_prod_right'.pow_const (1/(2:ℝ))).pow_const (2:ℕ)
    have q := product_powers P hx hy hl hh (by ring)
    refine le_trans ?_ (q.trans (mul_le_mul' (ENNReal.rpow_le_rpow hz hl.le)
      (ENNReal.rpow_le_rpow sq hh)))
    exact lintegral_mono (fun ω => clock_square (γ:=γ)
      (path_interp (Clock.spaceTime T) S b h₂ k hp ω))
  have out := cs (outside r) (z:=tailMass T μ r) (by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,
      lintegral_congr_ae (ae_restrict_of_ae heat),strip_box]
    exact le_iSup_of_le k (le_iSup_of_le hn le_rfl))
  have total := cs univ (z:=startMass T μ) (by
    rw [Measure.restrict_univ]
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact (heat_mass μ (by exact_mod_cast hT) hn).le)
  rw [Measure.restrict_univ] at total
  have hm : Measurable (normP ((Clock.spaceTime T).restrict (outside r)) 2 (coef b γ k v)) :=
    ((coef_meas hp b γ k).pow_const (2:ℝ)).lintegral_prod_right'.pow_const (1/(2:ℝ))
  exact direct_noise_bound (radius_fin T) he
    (X_meas T hp (path_rep hv)).aestronglyMeasurable hm
    (residual_init μ hk he hA) (direct_projected_energy μ b hk A hp hs)
    (split_cost b h₂ he hA k v) out total

end DirectProjection

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]

section CountFamily
variable (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (N : ∀ n, 2 ≤ n → Set Plane → Ωn n → ℕ)

include h in
theorem direct_strong_tail (hT : 0 < T)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n), CountEquation (Pn n) (N n hn) μ b (by omega : 0 < n) γ (u n) T)
    (A : ℕ → H T →L[ℝ] H T) (hcA : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (hsA : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 0)) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖A m (X T (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  have finish := directBound_zero (radius_fin T) (measure_ne_top μ.toMeasure univ)
    (nativeBound_fin μ h T) (startMass_fin T μ) (by linarith [h.sub] : 0 < 2-2*γ)
    (by linarith [h.low] : 0 ≤ 2*γ-1) (tail_zero μ hT) (start_zero μ) he
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp finish ε hε)).exists
  let K := (Icc (0:ℝ≥0) T) ×ˢ Icc (-r) r
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  filter_upwards [compact_contractions (hk.image (kernel_cont T)) A hcA hsA
    (show 0 < 1 / r by positivity)] with m hm
  have hloc : LocalBound (A m) r (ENNReal.ofReal (1/r)) := by
    constructor
    · intro x
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hcA m x)
    · intro t ht x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hm _ ⟨(t,x),⟨⟨bot_le,ht⟩,abs_le.mp hx⟩,rfl⟩)
  refine iSup_le fun n => iSup_le fun hn => ?_
  exact (direct_projection_error μ b (by omega : 0 < n) h hT hn
    (hp n hn) (hv n hn) (hs n hn) ENNReal.ofReal_ne_top hloc).trans hb

include h in
theorem direct_real_tail (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (m : ℕ), 0 < m →
      CountEquation (Pn n) (N n hn) μ b (by omega : 0 < n) γ (u n) m)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    ∃ Y : ∀ n, Ωn n → Lp ℝ 2 (box t),
      (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, (Y n ω : Plane → ℝ) =ᵐ[box t] value (slices (u n) ω)) ∧
      Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖basisTail e m (Y n ω)‖ₑ ∂Pn n))
        atTop (𝓝 0) := by
  obtain ⟨T₀,hN⟩ := exists_nat_gt t
  have pos : 0 < T₀ := by exact_mod_cast ht.trans_lt hN
  obtain ⟨le,A,hA,lim,eq⟩ := lift_box hN.le (strip_box T₀) e
  refine ⟨fun n ω => restrictL2 le (X T₀ (u n) ω), ?_, ?_⟩
  · intro n hn
    filter_upwards [X_ae T₀ (hp n hn) (path_rep (hv n hn))] with ω hω
    exact (restrictL2_ae le _).trans (ae_mono le hω)
  · have lim' := direct_strong_tail μ b h u N pos hp hv
      (fun n hn => hs n hn T₀ pos) A hA lim
    simp_rw [eq] at lim'
    exact lim'

end CountFamily

variable [∀ n, (Fn n).IsRightContinuous] {a : ℝ}

theorem driver_real_tail (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    ∃ Y : ∀ n, Ωn n → Lp ℝ 2 (box t),
      (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, (Y n ω : Plane → ℝ) =ᵐ[box t] value (slices (u n) ω)) ∧
      Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖basisTail e m (Y n ω)‖ₑ ∂Pn n))
        atTop (𝓝 0) := by
  cases driver with
  | @Truncated δ b' D hs =>
    refine marked_real_basis_tail D (fun n hn => truncated δ (by omega : 0 < n))
      μ b' h u ht (BridgeScale.C_lt_top δ).ne
      (fun n hn => truncated_scale δ (by omega : 0 < n)) hp hv ?_ e
    intro n hn N hN
    apply mild_of_finite _ _ _ _ _ (hp n hn)
    rw [truncated_intensity]
    exact hs n hn N hN
  | @Atomic δ b' D hs =>
    refine marked_real_basis_tail D (fun n hn => atomic δ (by omega : 0 < n))
      μ b' h u ht (C:=2) (by norm_num)
      (fun n hn => atomic_scale δ (by omega : 0 < n)) hp hv ?_ e
    intro n hn N hN
    apply mild_of_finite _ _ _ _ _ (hp n hn)
    rw [atomic_intensity]
    exact hs n hn N hN
  | @Direct b' N hs => exact direct_real_tail μ b' h u N ht hp hv hs e

theorem heat_projection_tail (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b)
    (Y : ∀ n, Ωn n → Lp ℝ 2 (box t))
    (hy : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, (Y n ω : Plane → ℝ) =ᵐ[box t] value (slices (u n) ω))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖basisTail e m (Y n ω)‖ₑ ∂Pn n))
      atTop (𝓝 0) := by
  obtain ⟨X₀,hx,lim⟩ := driver_real_tail μ b h u ht hp hv driver e
  exact real_tail_congr (v:=fun n ω => value (slices (u n) ω)) hx hy e lim

end SHEUnified.K2

#check SHEUnified.K2.simple_count_project
#print axioms SHEUnified.K2.simple_count_project
#check SHEUnified.K2.direct_projected_energy
#print axioms SHEUnified.K2.direct_projected_energy
#check SHEUnified.K2.direct_square
#print axioms SHEUnified.K2.direct_square
#check SHEUnified.K2.direct_projection_error
#print axioms SHEUnified.K2.direct_projection_error
#check SHEUnified.K2.direct_strong_tail
#print axioms SHEUnified.K2.direct_strong_tail
#check SHEUnified.K2.direct_real_tail
#print axioms SHEUnified.K2.direct_real_tail
#check SHEUnified.K2.driver_real_tail
#print axioms SHEUnified.K2.driver_real_tail
#check SHEUnified.K2.heat_projection_tail
#print axioms SHEUnified.K2.heat_projection_tail

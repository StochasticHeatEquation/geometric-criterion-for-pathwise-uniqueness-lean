import Group07.Box
import SHEUnified.K2.MarkedClock
import Actual.Residual
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace Unified.Group07
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index} {C : ℝ≥0∞}

section LayerBound
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {v : Paths.Field Ω}
  (D : MarkedPRM δ P F) (L : Layer δ k)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)

include h in
theorem mild_projection_error (hT : 0 < T) (hn : 2 ≤ k) (hc : C ≠ ∞)
    (hl : ScaleBound δ (weight L) a C)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : MildOn D L μ b hk γ v T)
    {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞) {A : H T →L[ℝ] H T}
    (hA : LocalBound A r ε) :
    (∫⁻ ω, ‖A (X T v ω)‖ₑ ∂P) ≤ residualBound T μ a γ C r ε := by
  have heat := expected_mean μ hk T hp (path_rep hv) (mild_expected D L μ b hk h hp hs)
  have hi := mild_uniform D L μ b hk h hT hn hc hl hp hv hs
  have cs (S : Set Plane) {z : ℝ≥0∞}
      (hz : (∫⁻ ω, mass ((Clock.spaceTime T).restrict S) (V v) ω ∂P) ≤ z) :
      (∫⁻ ω, normP ((Clock.spaceTime T).restrict S) a (coef b γ k v) ω ∂P) ≤
        envelope T μ a γ C z :=
    (expectation_interp (Clock.spaceTime T) S b h k hp).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hz (exponents h).1.le)
        (ENNReal.rpow_le_rpow hi (exponents h).2.1))
  have out := cs (outside r) (z := tailMass T μ r) (by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,
      lintegral_congr_ae (ae_restrict_of_ae heat), strip_box]
    exact le_iSup_of_le k (le_iSup_of_le hn le_rfl))
  have total := cs univ (z := startMass T μ) (by
    rw [Measure.restrict_univ]
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact (heat_mass μ (by exact_mod_cast hT) hn).le)
  rw [Measure.restrict_univ] at total
  refine (lintegral_mono (g:=fun ω => ‖A (deterministic T μ hk)‖ₑ +
    ‖A (X T v ω - deterministic T μ hk)‖ₑ) ?_).trans ?_
  · intro ω
    simpa only [map_sub,add_sub_cancel] using
      eNorm_add_le (A (deterministic T μ hk)) (A (X T v ω - deterministic T μ hk))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine add_le_add (residual_init μ hk he hA) ?_
  have hm := coef_meas hp b γ k
  have hm' : Measurable (normP ((Clock.spaceTime T).restrict (outside r)) a (coef b γ k v)) :=
    (hm.pow_const a).lintegral_prod_right'.pow_const (1/a)
  refine (mild_moment D L μ b hk h A hc hl hp hv hs).trans (mul_le_mul_right
    ((lintegral_mono (split_cost b h he hA k v)).trans ?_) _)
  rw [lintegral_add_left (hm'.const_mul (Tight.radius T)),lintegral_const_mul' _ _ (radius_fin T),
    lintegral_const_mul' _ _ he]
  exact add_le_add (mul_le_mul_right out _) (mul_le_mul_right total _)

end LayerBound

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
  [∀ n, (Fn n).IsRightContinuous]
  (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
  (L : ∀ n, 2 ≤ n → Layer δ n)
  (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
  (u : ∀ n, Paths.Field (Ωn n))

include h in
theorem mild_strong_tail (hT : 0 < T) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n), MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) T)
    (A : ℕ → H T →L[ℝ] H T) (hcA : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (hsA : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 0)) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖A m (X T (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r,hr,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp (residual_zero μ hT h hc he) ε hε)).exists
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
  exact (mild_projection_error (D n hn) (L n hn) μ b (by omega) h hT hn hc
    (hl n hn) (hp n hn) (hv n hn) (hs n hn) ENNReal.ofReal_ne_top hloc).trans hb

include h in
theorem mild_basis_tail (hT : 0 < T) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n), MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) T)
    (e : HilbertBasis ℕ ℝ (H T)) :
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖basisTail e m (X T (u n) ω)‖ₑ ∂Pn n))
      atTop (𝓝 0) :=
  mild_strong_tail D L μ b h u hT hc hl hp hv hs _ (basisTail_contract e) (basisTail_strong e)

include h in
theorem marked_real_basis_tail {t : ℝ} (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) N)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t))) :
    ∃ Y : ∀ n, Ωn n → Lp ℝ 2 (box t),
      (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, (Y n ω : Plane → ℝ) =ᵐ[box t] value (slices (u n) ω)) ∧
      Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖basisTail e m (Y n ω)‖ₑ ∂Pn n))
        atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have pos : 0 < N := by exact_mod_cast ht.trans_lt hN
  obtain ⟨le,A,hA,lim,eq⟩ := lift_box hN.le (strip_box N) e
  refine ⟨fun n ω => restrictL2 le (X N (u n) ω), ?_, ?_⟩
  · intro n hn
    filter_upwards [X_ae N (hp n hn) (path_rep (hv n hn))] with ω hω
    exact (restrictL2_ae le _).trans (ae_mono le hω)
  · have lim' := mild_strong_tail D L μ b h u pos hc hl hp hv
      (fun n hn => hs n hn N pos) A hA lim
    simp_rw [eq] at lim'
    exact lim'

end SHEUnified.K2

#check SHEUnified.K2.mild_projection_error
#print axioms SHEUnified.K2.mild_projection_error
#check SHEUnified.K2.mild_strong_tail
#print axioms SHEUnified.K2.mild_strong_tail
#check SHEUnified.K2.mild_basis_tail
#print axioms SHEUnified.K2.mild_basis_tail
#check SHEUnified.K2.marked_real_basis_tail
#print axioms SHEUnified.K2.marked_real_basis_tail

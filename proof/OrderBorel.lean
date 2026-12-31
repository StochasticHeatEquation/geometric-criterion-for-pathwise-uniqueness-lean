import OrderTerminal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Remove the L² restriction on the terminal test. The localization uses
   only the field's own square integral, not an integrable mass bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology Unified.Conv
namespace OrderChain.Borel
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open OrderChain.Projection OrderChain.Terminal
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b v : ScalarField Ω} {L M : ℝ}
    {A : Heat} {K : Rows A} {σ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω} {f : ℝ → ℝ}

def trunc (f : ℝ → ℝ) (k : ℕ) := (Icc (-(k:ℝ)) k).indicator f

lemma trunc_meas (hf : Measurable f) (k : ℕ) : Measurable (trunc f k) :=
  hf.indicator measurableSet_Icc

lemma trunc_le (hm : ∀ y, ‖f y‖ ≤ M) (k : ℕ) (y : ℝ) : ‖trunc f k y‖ ≤ M := by
  by_cases h : y ∈ Icc (-(k:ℝ)) k
  · simpa [trunc,h] using hm y
  simpa [trunc,h] using (norm_nonneg _).trans (hm y)

lemma trunc_mem (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (k : ℕ) :
    MemLp (trunc f k) 2 volume := by
  have h : (volume : Measure ℝ) (Icc (-(k:ℝ)) k) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  refine (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet M (Or.inr h)).mono
    (trunc_meas hf k).aestronglyMeasurable ?_
  filter_upwards with y
  by_cases he : y ∈ Icc (-(k:ℝ)) k
  · simp only [trunc,indicator_of_mem he]
    exact (hm y).trans (Real.le_norm_self M)
  simp [trunc,he]

lemma trunc_event (f : ℝ → ℝ) (y : ℝ) : ∀ᶠ k in atTop, trunc f k y = f y := by
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  filter_upwards [eventually_ge_atTop N] with k hk
  exact indicator_of_mem (abs_le.mp (hN.le.trans (Nat.cast_le.mpr hk))) f

theorem row_limit (hd : KernelDom K) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (t s : ℝ≥0) (y : ℝ) :
    Tendsto (fun k => propTest D K (trunc f k) t s y) atTop
      (𝓝 (propTest D K f t s y)) := by
  by_cases he : s = t
  · simp only [propTest,ite_eq_left he]
    exact tendsto_const_nhds.congr' ((trunc_event f y).mono fun _ e => e.symm)
  by_cases hs : s < t
  · simp only [propTest,ite_eq_right he,ite_eq_left hs]
    have hp := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
    have hk : Measurable (fun z => K.kernel (t,y) (s,z)) :=
      K.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    refine tendsto_integral_of_dominated_convergence
      (fun z => heatKernel ((t:ℝ)-s) (y-z) * M)
      (fun k => (hk.mul (trunc_meas hf k)).aestronglyMeasurable)
      ((integrable_heatKernel_sub hp y).mul_const M).integrableOn ?_ ?_
    · intro k
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul (hd t s hs y z) (trunc_le hm k z) (norm_nonneg _) (heatKernel_nonneg _ _)
    filter_upwards with z
    exact tendsto_const_nhds.congr' ((trunc_event f z).mono fun _ e => by simp only [e])
  simp only [propTest,ite_eq_right he,ite_eq_right hs,tendsto_const_nhds]

def fixed (D : Set ℝ) (K : Rows A) (μ : Start Ω) (R : Source Ω)
    (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  (∫ y in D, propTest D K f t 0 y ∂(μ ω).toMeasure) +
    (∫ q in Iic t ×ˢ D, propTest D K f t q.1 q.2 ∂(R ω).toMeasure)

lemma fixed_limit (hd : KernelDom K) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (μ : Start Ω) (R : Source Ω) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun k => fixed D K μ R (trunc f k) t ω) atTop (𝓝 (fixed D K μ R f t ω)) := by
  unfold fixed
  apply Tendsto.add
  · exact tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((test_meas K (trunc_meas hf k) t D).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ (test_bound hd hD (trunc_le hm k) t 0))
      (ae_of_all _ (row_limit hd hD hf hm t 0))
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun k => (test_meas K (trunc_meas hf k) t D).aestronglyMeasurable)
    (integrable_const _)
    (fun k => ae_of_all _ fun p => test_bound hd hD (trunc_le hm k) t p.1 p.2)
    (ae_of_all _ fun p => row_limit hd hD hf hm t p.1 p.2)

lemma sq_prod (T : ℝ≥0) {u : ScalarField Ω} (hp : PredictableField F u) :
    Terminal.sq P T u =
      ∫⁻ z, ‖slice u z.1 z.2‖ₑ ^ 2 ∂P.prod (Clock.spaceTime T) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  exact (lintegral_prod _ ((Tail.Pred.meas (H:=u) hp).eNorm.pow_const (2:ℕ)).aemeasurable).symm

lemma sq_limit (hd : KernelDom K) (hD : MeasurableSet D)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) (hs : IsStoppingTime F (liftTime σ))
    (hfin : energy P T 1 (diffAt σ v 0) ≠ ∞) (t : ℝ≥0) :
    let G := fun g => part σ t D K g b v
    Tendsto (fun k => Terminal.sq P T (G (trunc f k) - G f)) atTop (𝓝 0) := by
  intro G
  let x := diffAt σ v 0
  let z := fun k => G (trunc f k) - G f
  have hx := (hv.stopped (zero_field _ _ _) hs).pred
  have hz k : PredictableField F (z k) :=
    ((part_mem hd hD (trunc_meas hf k) (trunc_le hm k) hb hv hs t).sub
      (part_mem hd hD hf hm hb hv hs t)).pred
  have hX : Terminal.sq P T x ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.ofReal_ne_top (r:=Real.exp (1*T))) hfin) ?_
    rw [energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ω => cost_lower T (slice x ω) one_pos
  let C := (M+M)*L
  have hM := (norm_nonneg _).trans (hm 0)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hM hM) hb.nonneg
  let ρ := P.prod (Clock.spaceTime T)
  let dom := fun p : Ω × Plane => (ENNReal.ofReal C)^2 * ‖slice x p.1 p.2‖ₑ ^ 2
  have hd₁ : (∫⁻ p, dom p ∂ρ) ≠ ∞ := by
    unfold dom ρ
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),← sq_prod T hx]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hX
  have hd₂ (k) : (fun p : Ω × Plane => ‖slice (z k) p.1 p.2‖ₑ ^ 2) ≤ᵐ[ρ] dom := by
    filter_upwards with p
    unfold dom
    rw [← mul_pow]
    apply pow_le_pow_left₀ zero_le
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    by_cases he : 0 < p.2.1.toNNReal ∧
        (p.2.1.toNNReal : WithTop ℝ≥0) ≤ liftTime (cutAtTest σ t) p.1
    · have he' : (p.2.1.toNNReal : WithTop ℝ≥0) ≤ liftTime σ p.1 :=
        he.2.trans (WithTop.coe_le_coe.mpr (min_le_left _ _))
      simp only [z,G,x,slice,part,stopField,ite_eq_left he,Pi.sub_apply,testField,
        diffAt,ite_eq_left he',Pi.zero_apply,sub_zero,← sub_mul]
      rw [norm_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((norm_sub_le _ _).trans
        (add_le_add (test_bound hd hD (trunc_le hm k) t _ _) (test_bound hd hD hm t _ _)))
          (hb.bound _ _ _) (norm_nonneg _) (add_nonneg hM hM)) (norm_nonneg _)
    simp only [z,G,slice,part,stopField,ite_eq_right he,Pi.sub_apply,sub_self,norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  have hl : ∀ᵐ p ∂ρ, Tendsto (fun k => ‖slice (z k) p.1 p.2‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards with p
    have hf' : Tendsto (fun k => slice (z k) p.1 p.2) atTop (𝓝 0) := by
      by_cases he : 0 < p.2.1.toNNReal ∧
          (p.2.1.toNNReal : WithTop ℝ≥0) ≤ liftTime (cutAtTest σ t) p.1
      · simp only [z,G,slice,part,stopField,ite_eq_left he,Pi.sub_apply,testField]
        have hl' := (row_limit hd hD hf hm t p.2.1.toNNReal p.2.2).mul_const
          (b p.2.1.toNNReal p.1 p.2.2 * v p.2.1.toNNReal p.1 p.2.2)
        simpa only [sub_self] using hl'.sub_const
          (propTest D K f t p.2.1.toNNReal p.2.2 *
            (b p.2.1.toNNReal p.1 p.2.2 * v p.2.1.toNNReal p.1 p.2.2))
      simp only [z,G,slice,part,stopField,Pi.sub_apply,ite_eq_right he,sub_self,tendsto_const_nhds]
    simpa using ENNReal.Tendsto.pow (n:=2) hf'.eNorm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ:=ρ)
    (F:=fun k p => ‖slice (z k) p.1 p.2‖ₑ ^ 2) (f:=fun _ => (0:ℝ≥0∞)) dom
    (fun k => (Tail.Pred.meas (H:=z k) (hz k)).eNorm.pow_const _) hd₂ hd₁ hl
  rw [lintegral_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun k => (sq_prod T (hz k)).symm)

lemma scalar_fixed [IsProbabilityMeasure P] (B : Integral P F T) (ha : ScalarAdapted B)
    {U : ℕ → ScalarField Ω} (hu : ∀ k, FieldL2 P F T (U k)) (hv : FieldL2 P F T v)
    (he : Tendsto (fun k => Terminal.sq P T (U k - v)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k => B.scalar (U k) T) atTop (B.scalar v T) := by
  let X := fun k => B.scalar (U k - v) T
  have hm (k) : Measurable (X k) :=
    (ha _ ((hu k).sub hv) T le_rfl).mono (F.le T) le_rfl
  have h₂ := ENNReal.Tendsto.const_mul (a:=(B.a:ℝ≥0∞)) he (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h₂
  have hx : Tendsto (fun k => eLpNorm (X k) 2 P) atTop (𝓝 0) := by
    apply from_second hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h₂ (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))]
      with k hk
    exact B.scalar_variance _ ((hu k).sub hv) hk.ne
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero
  exact hx.congr' (Eventually.of_forall fun k =>
    eLpNorm_congr_ae (scalar_sub B (hu k) hv))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem subseq (B : Integral P F T) (ha : ScalarAdapted B)
    (hd : KernelDom K) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hv : FieldL2 P F T v) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (μ : Start Ω) (R : Source Ω) (ht : t ≤ T) (n : ℕ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T v n ω = T →
      Tendsto (fun i => state B D K μ R b 0 v (trunc f (k (l i))) t ω)
        atTop (𝓝 (state B D K μ R b 0 v f t ω)) := by
  have hs := layer_stop hv n
  have hp := (hv.stopped (zero_field P F T) hs).pred
  have hfin := cut_bound (P:=P) (T:=T) (fun _ => T) n hp (η:=1) one_pos
  have hl := scalar_fixed B ha (fun j =>
    part_mem hd hD (trunc_meas hf j) (trunc_le hm j) hb hv hs t)
    (part_mem hd hD hf hm hb hv hs t) (sq_limit hd hD hf hm hb hv hs hfin t)
  obtain ⟨l,hl',hL⟩ := (hl.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl',?_⟩
  have h₁ j := part_at B hd hD (trunc_meas hf j) (trunc_le hm j) hb hv hs ht
  have h₂ := part_at B hd hD hf hm hb hv hs ht
  filter_upwards [hL,ae_all_iff.mpr h₁,h₂] with ω hw he he' hω
  have hw' : Tendsto
      (fun i => B.scalar (testField D K (trunc f (k (l i))) t b v) t ω)
      atTop (𝓝 (B.scalar (testField D K f t b v) t ω)) := by
    rw [← he' hω]
    exact hw.congr' (Eventually.of_forall fun i => he _ hω)
  simp_rw [drop_drift]
  exact ((fixed_limit hd hD hf hm μ R t ω).comp
    (hk.tendsto_atTop.comp hl'.tendsto_atTop)).add hw'

/-- Upgrade bounded nonnegative L²-test order to all bounded
    nonnegative Borel tests for the original deterministic-time states.
    The inputs can have atoms at time zero or the observation time. -/
theorem bounded_tests {D' : Set ℝ} {A' : Heat} {K' : Rows A'}
    {b' : ScalarField Ω} {L' : ℝ} {μ' : Start Ω} {R' : Source Ω} {v' : ScalarField Ω}
    (B : Integral P F T) (ha : ScalarAdapted B)
    (hd : KernelDom K) (hd' : KernelDom K')
    (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hb : Multiplier F D b L) (hb' : Multiplier F D' b' L')
    (hv : FieldL2 P F T v) (hv' : FieldL2 P F T v')
    (ht : t ≤ T)
    (ho : ∀ g : ℝ → ℝ, Measurable g → (∀ y, ‖g y‖ ≤ M) → (∀ y, 0 ≤ g y) →
      MemLp g 2 volume → ∀ᵐ ω ∂P, 0 ≤ state B D K μ R b 0 v g t ω ∧
        state B D K μ R b 0 v g t ω ≤ state B D' K' μ' R' b' 0 v' g t ω)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (hpos : ∀ y, 0 ≤ f y) :
    ∀ᵐ ω ∂P, 0 ≤ state B D K μ R b 0 v f t ω ∧
      state B D K μ R b 0 v f t ω ≤ state B D' K' μ' R' b' 0 v' f t ω := by
  have hord (k) := ho _ (trunc_meas hf k) (trunc_le hm k)
    (fun y => by
      by_cases h : y ∈ Icc (-(k:ℝ)) k
      · simpa [trunc,h] using hpos y
      simp [trunc,h]) (trunc_mem hf hm k)
  have pair (n m : ℕ) : ∀ᵐ ω ∂P, layer T v n ω = T → layer T v' m ω = T →
      0 ≤ state B D K μ R b 0 v f t ω ∧
      state B D K μ R b 0 v f t ω ≤ state B D' K' μ' R' b' 0 v' f t ω := by
    obtain ⟨k,hk,hx⟩ := subseq B ha hd hD hb hv hf hm μ R ht n (k:=id) strictMono_id
    obtain ⟨l,hl,hy⟩ := subseq B ha hd' hD' hb' hv' hf hm μ' R' ht m hk
    filter_upwards [hx,hy,ae_all_iff.mpr hord] with ω ha₁ hb₁ hc hn hm'
    have hx' := (ha₁ hn).comp hl.tendsto_atTop
    exact ⟨ge_of_tendsto hx' (Eventually.of_forall fun i => (hc (k (l i))).1),
      le_of_tendsto_of_tendsto hx' (hb₁ hm') (Eventually.of_forall fun i => (hc (k (l i))).2)⟩
  filter_upwards [layer_cover hv,layer_cover hv',ae_all_iff.mpr
    (fun n => ae_all_iff.mpr (pair n))] with ω hl hr hh
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  exact hh n m hn hm

end OrderChain.Borel

#check OrderChain.Borel.bounded_tests
#print axioms OrderChain.Borel.row_limit
#print axioms OrderChain.Borel.sq_limit
#print axioms OrderChain.Borel.scalar_fixed
#print axioms OrderChain.Borel.bounded_tests

import L43.Impulse

/-! Bochner columns in the original Hilbert space, with a common
restriction identity at every deterministic prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}
open SHEUnified.R2 Unified.Theory07.Killing

variable {n : ℕ} (I : Inserts F n) {ξ : Ω → FiniteMeasure ℝ}
    (K : ℝ × ℝ → ℝ → ℝ) (hk : Measurable (Function.uncurry K))
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] Theory10.Window.slab K T (s,y))
    (V : Theory10.Window)

def pulse (T : ℝ≥0) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) : Space :=
  if r = ⊤ then 0 else ∫ y, A.atom T r.untopA y ∂μ.toMeasure

def output (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) : Space :=
  pulse A T 0 (ξ ω) + ∑ i, pulse A T (I.time i ω) (I.mass i ω)

theorem column_int (T s : ℝ≥0) (μ : FiniteMeasure ℝ) :
    Integrable (A.atom T s) μ.toMeasure := by
  have hm : Measurable (A.atom T s) := (A.meas T).comp measurable_prodMk_left
  exact (integrable_const (heatNorm T)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => A.le y (show 0 ≤ s from bot_le) (by simp))

theorem pulse_norm (T : ℝ≥0) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :
    ‖pulse A T r μ‖ ≤ heatNorm T * μ.mass := by
  unfold pulse
  split
  · rw [norm_zero]
    unfold heatNorm
    positivity
  · exact norm_integral_le_of_norm_le_const
      (ae_of_all _ fun y => A.le y (show 0 ≤ r.untopA from bot_le) (by simp))

theorem output_norm (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) :
    ‖output A I ξ T ω‖ ≤ heatNorm T * (((ξ ω).mass + ∑ i, (I.mass i ω).mass : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_add,NNReal.coe_sum,mul_add,Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add (pulse_norm A T 0 _)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => pulse_norm A T _ _)))

theorem pulse_inner (hA : RestrictsHeat A) (hS : S ≤ T)
    (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (x : Space) :
    ⟪past S x,pulse A T r μ⟫ = ⟪x,pulse A S r μ⟫ := by
  unfold pulse
  by_cases hr : r = ⊤
  · simp [hr]
  rw [ite_eq_right hr,ite_eq_right hr,← integral_inner (column_int A T _ μ),
    ← integral_inner (column_int A S _ μ)]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [past_inner,hA hS])

theorem output_prefix (hA : RestrictsHeat A) (hS : S ≤ T)
    (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) :
    past S (output A I ξ T ω) = output A I ξ S ω := by
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner]
  simp only [output,inner_add_right,inner_sum,pulse_inner A hA hS]

include hk ha in
theorem pulse_eq (T : ℝ≥0) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :
    ⇑(pulse A T r μ) =ᵐ[Clock.spaceTime T]
      fun p => if r < (p.1.toNNReal : WithTop ℝ≥0) then impulse K r μ p else 0 := by
  by_cases hr : r = ⊤
  · filter_upwards with p
    have hn : ¬ r < (p.1.toNNReal : WithTop ℝ≥0) := not_lt.mpr (le_top.trans_eq hr.symm)
    exact (show pulse A T r μ p = 0 by simp [pulse,hr]).trans
      (ite_eq_right hn).symm
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp hr
  let V (z : ℝ × ℝ × ℝ) := Theory10.Window.slab K T (s,z.1) z.2
  have hm : Measurable V := (Theory10.Window.slab_meas hk T).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hv (y : ℝ) : (fun p => V (y,p)) =ᵐ[volume] A.atom T s y := (ha T s y).symm
  have he := Parametric.integral_ae (column_int A T s μ) hm hv
  rw [open_clock_strip]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae he] with p hp hep
  simp only [pulse,ite_eq_right hr,WithTop.coe_lt_coe]
  refine hep.symm.trans ?_
  have heq : s < p.1.toNNReal ↔ (s : ℝ) < p.1 := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.1.le]
  by_cases h : (s : ℝ) < p.1
  · rw [ite_eq_left (heq.mpr h)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [V,Theory10.Window.slab,Theory10.Window.lag,ite_eq_left (And.intro h hp.1.2)]
    rfl
  simp [V,Theory10.Window.slab,h,heq]

include hk ha in
theorem output_eq (ξ : Ω → FiniteMeasure ℝ) (T : ℝ≥0) (ω : Ω) :
    ⇑(output A I ξ T ω) =ᵐ[Clock.spaceTime T] data I K ξ ω := by
  have had := Lp.coeFn_add (pulse A T 0 (ξ ω)) (∑ i, pulse A T (I.time i ω) (I.mass i ω))
  have hsum := Lp.coeFn_finsetSum Finset.univ fun i => pulse A T (I.time i ω) (I.mass i ω)
  have h0 := pulse_eq A K hk ha T 0 (ξ ω)
  have h1 := ae_all_iff.mpr (fun i => pulse_eq A K hk ha T (I.time i ω) (I.mass i ω))
  rw [spaceTime_eq] at h0 h1 ⊢
  filter_upwards [h0,h1,ae_restrict_of_ae had,ae_restrict_of_ae hsum,
    ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p he hf h2 h3 hp
  have ht : (0 : WithTop ℝ≥0) < (p.1.toNNReal : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hp.1)
  refine h2.trans ?_
  rw [Pi.add_apply,h3,Finset.sum_apply,he,ite_eq_left ht]
  unfold data beforeInput
  congr 1
  · simp [impulse,initial]
  · exact Finset.sum_congr rfl (fun i _ => hf i)

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.output_eq
#print axioms Unified.Theory11.BandClosure.output_prefix
#print axioms Unified.Theory11.BandClosure.output_norm

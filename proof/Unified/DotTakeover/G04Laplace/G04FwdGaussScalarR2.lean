import Unified.DotTakeover.G04Laplace.G04FwdStableBackwardR1
import Unified.Theory05.GridIto
import Unified.Theory05.WalshApplication

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Mild Unified.Local16 Theory05.Walsh
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
namespace G04.Dual.Forward

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {G : ℝ≥0 → Ω → ℝ → ℝ} {A : ℝ} {T s t : ℝ≥0} {B : Set Ω}

def gaussianMode (W : WhiteNoise P F) (p : PredictableField F G) (l : LocallySquareIntegrable P G)
    (r : ℝ≥0) (ω : Ω) :=
  Real.exp (-(Real.sqrt 2 * localIntegral W p l r ω) - energy G r ω)

/-- The actual normalized Gaussian exponential is a true martingale on
every finite horizon whenever the original local integral has a pathwise
one-sided lower bound. Uses the verified RealIto and native square clock. -/
theorem gaussian_mode_martingale (W : WhiteNoise P F) (p : PredictableField F G)
    (l : LocallySquareIntegrable P G)
    (hb : ∀ᵐ ω ∂P, ∀ r, -(Real.sqrt 2 * localIntegral W p l r ω) ≤ A)
    (T : ℝ≥0) :
    Martingale (cap (gaussianMode W p l) T) F P := by
  let X := localIntegral W p l
  let q := energy G
  let Z := gaussianMode W p l
  let Zc := cap Z T
  have hX := localIntegral_spec W p l
  have hq : q 0 = 0 := by funext ω; simp [q,energy,pathEnergy]
  have ha : Adapted F q := fun r => (p.measurable_pathEnergy r).ennreal_toReal
  have hr : ∀ᵐ ω ∂P, Monotone (fun r => q r ω) ∧ Continuous (fun r => q r ω) := by
    filter_upwards [regular p l,ae_all_iff.mpr (fun n : ℕ => l n)] with ω hc hf
    refine ⟨fun s t hst => ?_,hc⟩
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hf n) (pathEnergy_mono G ω hn.le))
      (pathEnergy_mono G ω hst)
  obtain ⟨σ,hσ,hj⟩ := joint_of_scalar W p l (scalar W) (fun i : Fin 0 => Fin.elim0 i)
  have hs : Locally (fun Z => Martingale Z F P) F (fun r ω => X r ω ^ 2 - q r ω) P := by
    apply local_zero hσ _ (fun n => (hj n).2.1)
    funext ω
    simp [X,q,hX.2.1,hq]
  obtain ⟨τ,hτ,hm⟩ := Grid.real_ito X q hX.2.1 hq
    (fun r => (hX.2.2.1 r).measurable) ha (ae_of_all _ hX.1.1) hr hX.2.2.2.1 hs T 1
    (fun _ => modeTest (-Real.sqrt 2))
  have hmode : (modeTest (-Real.sqrt 2)).correct X q = Z := by
    rw [real_cancel]
    funext r ω
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    unfold Z gaussianMode mode X q
    rw [show (-Real.sqrt 2)^2 = 2 by rw [neg_sq,hs]]
    ring_nf
  have hmτ (n : ℕ) : Martingale (stoppedProcess Zc (τ n)) F P := by
    have hm0 := hm n 0
    change Martingale (stoppedProcess (cap ((modeTest (-Real.sqrt 2)).correct X q) T) (τ n)) F P at hm0
    rw [hmode] at hm0
    exact hm0
  have hZ : Adapted F Z := by
    intro r
    exact (((hX.2.2.1 r).measurable.const_mul _).neg.sub (ha r)).exp
  have haZc : Adapted F Zc := fun r =>
    (hZ (min r T)).mono (F.mono (min_le_left ..)) le_rfl
  have hbound : ∀ᵐ ω ∂P, ∀ r, ‖Zc r ω‖ ≤ Real.exp A := by
    filter_upwards [hb] with ω hw r
    unfold Zc cap Z gaussianMode
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact (sub_le_self _ ENNReal.toReal_nonneg).trans (hw _)
  have hi (r) : Integrable (Zc r) P :=
    (integrable_const (Real.exp A)).mono' ((haZc r).mono (F.le r) le_rfl).aestronglyMeasurable
      (hbound.mono fun _ hw => hw r)
  let V := fun n r ω => stoppedProcess Zc (τ n) r ω
  have hlim (r) (C : Set Ω) : Tendsto (fun n => ∫ ω in C, V n r ω ∂P) atTop
      (𝓝 (∫ ω in C, Zc r ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp A)
      (fun n => ((hmτ n).integrable r).integrableOn.1) (integrable_const _)
      (fun n => ae_restrict_of_ae (hbound.mono fun _ hw => hw _)) (ae_restrict_of_ae ?_)
    filter_upwards [hτ.tendsto_top] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually (lt_mem_nhds (WithTop.coe_lt_top r))] with n hn
    exact (stoppedProcess_eq_of_le hn.le).symm
  refine ⟨fun r => (haZc r).stronglyMeasurable,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (haZc s).aestronglyMeasurable).symm
  intro C hC _
  exact tendsto_nhds_unique_of_eventuallyEq (hlim s C) (hlim t C)
    (Eventually.of_forall fun n => (hmτ n).setIntegral_eq hst hC)

def gaussianRate (G : ℝ≥0 → Ω → ℝ → ℝ) (p : ℝ≥0 × Ω) :=
  ∫⁻ y, ‖G p.1 p.2 y ^ 2‖ₑ ∂volume

theorem gaussianRate_meas (p : PredictableField F G) :
    Measurable[F.predictable] (gaussianRate G) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (p.pow_const 2).eNorm.lintegral_prod_right'

theorem gaussian_cum_eq (p : PredictableField F G) (r : ℝ≥0) (ω : Ω) :
    cum (fun t => gaussianRate G (t,ω)) r = pathEnergy G r ω := by
  have hf : Measurable (fun t : ℝ≥0 => gaussianRate G (t,ω)) := ((gaussianRate_meas p).mono (predictable_le_ambient F) le_rfl).comp
    (measurable_prodMk_right (y:=ω))
  unfold cum
  rw [time_change hf 0 r]
  rfl

/-- True Gaussian exponential generator on the original white noise, for
the same one-sided bound used in the stable scalar generator. -/
theorem gaussian_scalar_generator (W : WhiteNoise P F) (p : PredictableField F G)
    (l : LocallySquareIntegrable P G)
    (hb : ∀ᵐ ω ∂P, ∀ r, -(Real.sqrt 2 * localIntegral W p l r ω) ≤ A)
    (hst : s ≤ t) (ht : t ≤ T) (hB : MeasurableSet[F s] B) :
    let f := gaussianRate G
    let Y := fun r ω => ENNReal.ofReal (Real.exp (-(A+Real.sqrt 2*localIntegral W p l r ω)))
    (∫⁻ ω in B, Y t ω ∂P) = (∫⁻ ω in B, Y s ω ∂P) +
      ∫⁻ r in Ioc s t, ∫⁻ ω in B, Y r ω * ENNReal.ofReal ((f (r,ω)).toReal)
        ∂P ∂timeMeasure := by
  intro f Y
  let Z := cap (gaussianMode W p l) T
  let k := ENNReal.ofReal (Real.exp (-A))
  have hm : Martingale Z F P := gaussian_mode_martingale W p l hb T
  have hZ : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω := ae_of_all _ fun _ _ => (Real.exp_pos _).le
  have hz : ∀ᵐ ω ∂P, Z 0 ω = 1 := by
    apply ae_of_all
    intro ω
    simp [Z,cap,gaussianMode,(localIntegral_spec W p l).2.1,energy,pathEnergy]
  have hf : Measurable[F.predictable] f := gaussianRate_meas p
  have hfin : ∀ᵐ ω ∂P, cum (fun r => f (r,ω)) t < ∞ := by
    filter_upwards [l t] with ω hw
    rw [show f = gaussianRate G from rfl,gaussian_cum_eq p]
    exact hw.lt_top
  let V := fun r ω => k*(ENNReal.ofReal (Z r ω) * clockE f 1 (r,ω))
  have hV := unwind hm hZ hz hst hB hf (by norm_num : 0 ≤ (1:ℝ)) hfin
  simp only [one_mul] at hV
  have h' := congrArg (k * ·) hV
  simp only [mul_add,← lintegral_const_mul' _ _ (show k ≠ ∞ from ENNReal.ofReal_ne_top),
    ← mul_assoc] at h'
  have h'' : (∫⁻ ω in B, V t ω ∂P) = (∫⁻ ω in B, V s ω ∂P) +
    ∫⁻ r in Ioc s t, ∫⁻ ω in B, V r ω * ENNReal.ofReal ((f (r,ω)).toReal) ∂P ∂timeMeasure := by
    simpa only [V,mul_assoc] using h'
  have hEq (r) (hr : r ≤ T) (ω : Ω) : V r ω = Y r ω := by
    unfold V Z cap gaussianMode clockE k Y f
    rw [min_eq_left hr,gaussian_cum_eq p]
    simp only [one_mul,energy]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  calc
    _ = ∫⁻ ω in B, V t ω ∂P := lintegral_congr fun ω => (hEq t ht ω).symm
    _ = _ := h''
    _ = _ := by
      simp_rw [hEq s (hst.trans ht)]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact lintegral_congr fun ω => by rw [hEq r (hr.2.trans ht)]

end G04.Dual.Forward
#print axioms G04.Dual.Forward.gaussian_mode_martingale
#print axioms G04.Dual.Forward.gaussianRate_meas
#print axioms G04.Dual.Forward.gaussian_cum_eq
#print axioms G04.Dual.Forward.gaussian_scalar_generator

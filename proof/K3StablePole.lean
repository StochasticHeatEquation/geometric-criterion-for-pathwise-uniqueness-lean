import K3StableMild
import Unified.Local17.JumpRoot
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Theory10 Group13.Band Unified.Local19
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {T d : ℝ≥0} {f : AbsorptionSign.Test}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {ι : Type*} [Countable ι]

open Group13.Absorbing SHEClosed.Actual White
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {g : Ω → ℝ → ℝ}

theorem pole_clock (sol : LocalSolution D γ μ X u) (b T : ℝ≥0) (ht : 0 < T) (x : ℝ) :
    ∀ᵐ w ∂P, Tail.clock a.val 0 T (pole T x γ (after b u)) w ≠ ∞ := by
  have h := sol.weakSolution
  have hpos : 0 < b+T := add_pos_of_nonneg_of_pos b.2 ht
  have hc := terminal_clock h.paths a.property.1 a.property.2.le h.admissible.1 h.admissible.2
    (jumpC_ne _ _) (weak_stable_mass h) (weak_stable_strips h) hpos x
  let H := probe u γ (b+T:ℝ≥0) x (b+T)
  have hp : Tail.Pred F H :=
    Gaussian.predictable_integrand h.paths.predictable γ (terminal_meas (b+T) x)
  filter_upwards [ae_lt_top (hp.clock a.val 0 (b+T)) hc] with w hw
  let v : Paths.Field Ω := fun s z y => ‖H s z y‖₊
  have eq (t : ℝ≥0) (G : ℝ≥0 → Ω → ℝ → ℝ) (mg : Tail.Pred (later F b) G) :
      Tail.clock a.val 0 t G w =
        ∫⁻ p, Clock.power (fun s z y => ‖G s z y‖₊) a.val w p ∂Clock.spaceTime t := by
    rw [Clock.spaceTime,lintegral_prod _ (show Measurable (Clock.power
        (fun s z y => ‖G s z y‖₊) a.val w) from
        ((mg.meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _)).aemeasurable]
    rfl
  have old : (∫⁻ p, Clock.power v a.val w p ∂Clock.spaceTime (b+T)) < ∞ := by
    rw [Clock.spaceTime,lintegral_prod _ (show Measurable (Clock.power v a.val w) from
      ((hp.meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _)).aemeasurable]
    exact hw
  have hu := Unified.Shift.field (τ:=fun _ => b) (isStoppingTime_const F b) sol.paths.predictable
  rw [eq T (pole T x γ (after b u)) (pole_pred hu T x γ)]
  have hl : (∫⁻ p, Clock.power (after b v) a.val w p ∂Clock.spaceTime T) < ∞ := by
    rw [Conv.spaceTime_eq] at old
    have hh := Unified.Shift.power_shift (fun _ : Ω => b) v a.val w T
    change (∫⁻ p, Clock.power (after b v) a.val w p ∂Clock.spaceTime T) = _ at hh
    rw [hh]
    exact lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono
      (preimage_mono (Ioc_subset_Ioc_left b.coe_nonneg)) le_rfl) le_rfl) old
  refine ne_top_of_le_ne_top hl.ne (lintegral_mono_ae ?_)
  have ae : ∀ᵐ p ∂Clock.spaceTime T, p.1 ∈ Ioc (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae] with p hq
  have hs : p.1.toNNReal ∈ Ioc 0 T :=
    ⟨Real.toNNReal_pos.mpr hq.1,Real.toNNReal_le_iff_le_coe.mpr hq.2⟩
  have he := congrFun (congrFun (congrFun (post_probe b T x γ u) p.1.toNNReal) w) p.2
  simp only [Tail.window,ite_eq_left hs,Real.inner_apply,one_mul,stopField,
    WithTop.coe_le_coe,ite_eq_left (show 0 < p.1.toNNReal ∧ p.1.toNNReal ≤ T from hs)] at he
  simp only [Clock.power,he,v,after,H,le_refl]

#print axioms pole_clock
end SHEUnified.K3.Cut
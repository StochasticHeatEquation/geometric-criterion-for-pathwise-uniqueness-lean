import DotL11Reaction

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

theorem path_slices (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) (δ : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ)),
      Integrable (slice a ω ((T:ℝ)+δ-v)) ∧
        Integrable (fun y => slice a ω ((T:ℝ)+δ-v) y ^ 2) := by
  filter_upwards [(regularized_bounds sol (le_refl μ.mass)).1.energy.paths] with ω hw
  have e : (volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T) =
      ((volume : Measure ℝ).restrict (Ioo 0 (T:ℝ))).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod]
    change (_ : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) (T:ℝ) ×ˢ (univ : Set ℝ)) = _
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  have h₁ := (hw T).2.2
  have h₂ := (hw T).2.1.integrable_sq
  unfold IntegrableOn at h₁
  rw [e] at h₁ h₂
  have hi : ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioo 0 (T:ℝ)),
      Integrable (slice a ω v) ∧ Integrable (fun y => slice a ω v y ^ 2) :=
    h₁.prod_right_ae.and h₂.prod_right_ae
  have hh := ((volume : Measure ℝ).measurePreserving_sub_left ((T:ℝ)+δ)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp hi)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem measurableSet_Ioo] with v hv hv'
  exact hv ⟨sub_pos.mpr hv'.2,by linarith [hv'.1]⟩

theorem price_split (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ)),
      price r γ K e R δ T a n v ω =
        linearRate K e R δ T a n v ω +
        reaction α ((T:ℝ)+δ) (signal r γ K e R δ T a n) ω v := by
  filter_upwards [path_slices sol T δ] with ω hw
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hw ⊢
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioo] with v hi hv
  let b := (T:ℝ)+δ
  let t := clock b v
  have hpos := sub_pos.mpr (show v < b from hv.2)
  have ht : (t:ℝ) = b-v := Real.coe_toNNReal _ hpos.le
  have ht' : 0 < t := Real.toNNReal_pos.mpr hpos
  have htime : b-t = v := by rw [ht,sub_sub_cancel]
  have hu : Measurable (slice a ω (b-v)) :=
    (ClockRoot.realField_meas (scheme_data sol).predictable ω).comp
      (measurable_prodMk_left (x:=b-v))
  have h := split_space ok r hk he (hd.trans hv.1) R hu
    (fun _ => NNReal.coe_nonneg _) hi.1 hi.2
  change readPrice r γ K e R (clock b) a (cut a T n) v ω =
    (if t ≤ cut a T n ω then ∫ y, (a t ω y : ℝ) * heat K e R v y else 0) +
    (∫⁻ y : ℝ, ‖signal r γ K e R δ T a n t ω y‖ₑ ^ α).toReal
  by_cases hc : t ≤ cut a T n ω
  · have hc' : clock b v ≤ cut a T n ω := hc
    rw [readPrice,ite_eq_left hc',ite_eq_left hc]
    refine h.trans ?_
    have hv' : (T:ℝ)+δ-t = v := htime
    simp only [signal,stopField,WithTop.coe_le_coe,ht',hc,and_self,ite_true,
      amplitude_eq_active r ok.pos,hv']
    rfl
  · have hc' : ¬clock b v ≤ cut a T n ω := hc
    rw [readPrice,ite_eq_right hc',ite_eq_right hc]
    simp only [signal,stopField,WithTop.coe_le_coe,hc,and_false,ite_false,eNorm_zero,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans ok.lower),lintegral_zero,ENNReal.toReal_zero,
      add_zero]

theorem linear_charge_eq (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc δ ((T:ℝ)+δ)) :
    ∀ᵐ ω ∂P, linearCharge K e R δ T a n s ω =
      primitive ((T:ℝ)+δ) (price r γ K e R δ T a n) s ω -
      (Tail.clock α 0 (clock ((T:ℝ)+δ) s) (signal r γ K e R δ T a n) ω).toReal := by
  have hp := (scheme_data sol).predictable
  have hm := signal_pred hp r γ K e R δ T n
  have hb := signal_clock ok r hp hk he hd R T n
  have hfull := physical_rate ok r hp hk he hd R T n
  filter_upwards [price_split ok sol hk he hd R T n] with ω hw
  have hsub : Ioc s ((T:ℝ)+δ) ⊆ Ioc δ ((T:ℝ)+δ) := Ioc_subset_Ioc_left hs.1
  have hs' := (hfull.full ω).mono_set hsub
  obtain ⟨hi,heq⟩ := reaction_int (α:=α) hm hs.2 ω
    (ne_top_of_le_ne_top (signalCost_ne _ _ _ _ _) (hb _ ω))
  rw [← heq,linearCharge,primitive,primitive,← integral_sub hs' hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw] with v hv
  rw [hv,add_sub_cancel_right]

def MovingTest (P : Measure Ω) (K e R δ : ℝ) (T : ℝ≥0)
    (μ : Unified.Laplace30.State) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s ∈ Icc δ ((T:ℝ)+δ), ∀ᵐ ω ∂P,
    let t := clock ((T:ℝ)+δ) s
    level K e R δ T X a n t ω = start K e R δ T μ + I t ω -
      linearCharge K e R δ T a n s ω

theorem weak_of_moving (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) {n : ℕ} {I : ℝ≥0 → Ω → ℝ}
    (h : MovingTest P K e R δ T μ X a n I) :
    WeakRead P r γ K e R δ T μ X a n I := by
  intro s hs
  filter_upwards [h s hs,linear_charge_eq ok sol hk he hd R T n hs] with ω hw heq
  dsimp only at hw ⊢
  rwa [← heq]

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end

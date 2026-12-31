import Unified.DotTakeover.OriginalHeat05
import Unified.DotTakeover.OriginalClockPaths05
import Joint.Moments
import Unified.Local16.RegBoundsActual
import Unified.MildWalshRestart

/- Physical -/
/-! One original-noise integral up to T, identified simultaneously at all
    t <= T. The terminal heat pole R is strictly beyond T. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Original05 Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {T r s δ : ℝ≥0} {R x D : ℝ}

open ProbabilityTheory
open SHEClosed.Actual (white_local)
open RegularizedBounds (onTime_cut clip prim_clip)
variable [F.IsComplete P] [F.IsRightContinuous]

/-- Physical scalar integral on the original probability space. -/
def Integral (L : Driver P F a) (H : ℝ≥0 → Ω → ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  match L with
  | .white W => ∃ (p : PredictableField F H) (l : LocallySquareIntegrable P H),
      ∀ᵐ ω ∂P, ∀ t, I t ω = Real.sqrt 2 * localIntegral W p l t ω
  | .marked N => Compensated N (fun z => H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0) I

variable {L : Driver P F a} {c : Scheme a}

abbrev raw (b : Paths.Field Ω) (T : ℝ≥0) (R x : ℝ) :=
  integrand 1 b (onTime T (MildKernel.φ R x))

private theorem simultaneous {I : ℝ≥0 → Ω → ℝ} (hR : (T:ℝ) < R)
    (h : L.Equation c γ μ X u)
    (hc : ∀ ω, ∀ t, ContinuousWithinAt (fun z => I z ω) (Ioi t) t)
    (he : ∀ t ≤ T, ∀ᵐ ω ∂P,
      evolve (X t ω) (R-t) x = evolve μ R x + I t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, evolve (X t ω) (R-t) x = evolve μ R x + I t ω := by
  filter_upwards [equation_heat h,he T le_rfl,
    ae_all_iff.mpr fun n => he (min (denseSeq ℝ≥0 n) T) (min_le_right ..)] with ω hy hT hw t ht
  rcases ht.eq_or_lt with rfl|hlt
  · exact hT
  have htR := lt_trans (show (t:ℝ) < T from hlt) hR
  have ha := hy.2.2 R (lt_of_le_of_lt t.val_nonneg htR) x t htR
  apply tendsto_nhds_unique_of_frequently_eq ha.1.tendsto
    (tendsto_const_nhds.add (hc ω t).tendsto)
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hv hlt))
  have hn' := lt_min_iff.mp hn.2
  exact ⟨_,hsub ⟨hn.1,hn'.1⟩,by simpa only [min_eq_left hn'.2.le,probe] using hw n⟩

private theorem jump_shorter {α : Stable.Index} {N : MarkedPRM α P F}
    {I K : ℝ≥0 → Ω → ℝ} {φ : Family} {t : ℝ≥0} (ht : t ≤ T)
    (hi : Compensated N (timeMarkField 1 b (onTime T φ)) I)
    (hk : Compensated N (timeMarkField 1 b (onTime t φ)) K) :
    K t =ᵐ[P] I t := by
  have he : timeMarkField 1 b (onTime t φ) =
      timeMarkField 1 (clip (fun _ => t) b) (onTime T φ) := by
    funext z
    by_cases hz : z.2.1 ≤ t <;> simp [timeMarkField,onTime_cut ht,clip,hz]
  rw [he] at hk
  have hh : IsIntegral N
      (fun ω q => timeMarkField 1 (clip (fun _ => t) b) (onTime T φ) (ω,q))
      (fun s ω => I (min s t) ω) := by
    intro v ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hi.isIntegral v ε hε) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    rintro ω ⟨y,hy,h⟩
    exact ⟨min y t,(min_le_left ..).trans hy,by simpa only [prim_clip] using h⟩
  filter_upwards [hk.isIntegral.unique hh] with ω hw
  simpa only [min_self] using hw t

private theorem white {W : WhiteNoise P F} {c : Scheme 2}
    (h : WhiteEquation W c γ μ X u) (hR : (T:ℝ) < R) (x : ℝ) :
    ∃ I, Integral (.white W) (raw (amplitude c γ u) T R x) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, evolve (X t ω) (R-t) x = evolve μ R x + I t ω := by
  have g := Gaussian.root_input W h
  obtain ⟨_,_,hJ⟩ := g.operator T
  obtain ⟨p,l,_⟩ := hJ _ (MildKernel.good_onTime hR x)
  refine ⟨fun t ω => Real.sqrt 2 * localIntegral W p l t ω,
    ⟨p,l,ae_of_all _ fun _ _ => rfl⟩,?_⟩
  apply simultaneous (L:=.white W) (c:=c) (γ:=γ) (u:=u) hR h
    (fun ω t => (continuous_const.mul ((localIntegral_spec W p l).1.1 ω)).continuousWithinAt)
  intro t ht
  have htR := lt_of_le_of_lt (show (t:ℝ) ≤ T from ht) hR
  obtain ⟨J,op,hK⟩ := g.operator t
  obtain ⟨q,k,e⟩ := hK _ (MildKernel.good_onTime htR x)
  have hw := white_local W q p k l (isStoppingTime_const F t)
    (fun v ω y _ hv => by
      simp only [integrand,onTime_cut ht _ v y,ite_eq_left (WithTop.coe_le_coe.mp hv)]) t
  filter_upwards [op.smoothed h.choose.cadlag h.choose.initial htR x,e,hw] with ω he hi hj
  rw [he,hi,hj le_rfl]
  simp only [Pi.mul_apply]

private theorem marked {α : Stable.Index} {N : MarkedPRM α P F} {c : Scheme α.val}
    (h : MarkedEquation N c γ μ X u) (hR : (T:ℝ) < R) (x : ℝ) :
    ∃ I, Integral (.marked N) (raw (amplitude c γ u) T R x) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, evolve (X t ω) (R-t) x = evolve μ R x + I t ω := by
  have g := Stable.root_input (D:=N) h
  obtain ⟨_,_,hJ⟩ := g.operator T
  obtain ⟨_,j,_⟩ := hJ _ (MildKernel.good_onTime hR x)
  have hi := (N.integral_spec j.localCost j.predictable).compensated j.predictable j.localCost
  refine ⟨N.integral j.localCost j.predictable,hi,?_⟩
  apply simultaneous (L:=.marked N) (c:=c) (γ:=γ) (u:=u) hR h
    (fun ω t => (N.integral_cadlag j.localCost j.predictable ω).isRightContinuous t)
  intro t ht
  have htR := lt_of_le_of_lt (show (t:ℝ) ≤ T from ht) hR
  obtain ⟨J,op,hK⟩ := g.operator t
  obtain ⟨K,k,e⟩ := hK _ (MildKernel.good_onTime htR x)
  filter_upwards [op.smoothed h.choose.cadlag h.choose.initial htR x,e,jump_shorter ht hi k]
    with ω he hk hj
  rw [he,hk,hj]

theorem physical (h : SchemePath L c γ μ X u) (hR : (T:ℝ) < R) (x : ℝ) :
    ∃ I, Integral L (raw (amplitude c γ u) T R x) I ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, evolve (X t ω) (R-t) x = evolve μ R x + I t ω := by
  have q := h.original_equation05
  cases L with
  | white W => exact white (W:=W) (c:=c) (u:=u) (γ:=γ) q hR x
  | marked N => exact marked (N:=N) (c:=c) (u:=u) (γ:=γ) q hR x

#check @physical
#print axioms physical
end Unified.Local16.Window05
end

/- Scale -/
/-! Deterministic scaling. In this namespace a denotes the noise index alpha.
    The mass exponent called a in the paper is massPower a gamma. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

abbrev k := SHEClosed.Joint.scaling
def massPower (a γ : ℝ) := k a γ + 1/2
def ν (a : ℝ) := 3 / (2*a)
def time (r s v : ℝ≥0) := r + s*v
def pole (r s : ℝ≥0) (D : ℝ) := (r:ℝ) + (s:ℝ)*D
def space (s : ℝ≥0) (z : ℝ) := Real.sqrt (s:ℝ) * z
def back (s : ℝ≥0) (z : ℝ) := z / Real.sqrt (s:ℝ)
def scale (s : ℝ≥0) (k : ℝ) := (s:ℝ)^(-k)

theorem time_mono (r s : ℝ≥0) : Monotone (time r s) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ s)) _

@[simp] theorem time_zero (r s : ℝ≥0) : time r s 0 = r := by simp [time]

theorem time_lt_pole (r : ℝ≥0) (hs : 0 < s) (hD : (δ:ℝ) < D) :
    (time r s δ : ℝ) < pole r s D := by
  simp only [time,pole,NNReal.coe_add,NNReal.coe_mul]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hD hs) _

theorem scale_pos (hs : 0 < s) (k : ℝ) : 0 < scale s k := Real.rpow_pos_of_pos hs _

theorem scale_inv (hs : 0 < s) (k : ℝ) : scale s k = 1 / (s:ℝ)^k := by
  rw [scale,Real.rpow_neg (show 0 ≤ (s:ℝ) from hs.le),one_div]

theorem balance (ha : 0 < a) (hg : γ < 1) :
    1/2 - k a γ * γ - ν a = -k a γ := by
  have hn : 0 < a - a * γ := sub_pos.mpr (mul_lt_of_lt_one_right ha hg)
  unfold k SHEClosed.Joint.scaling ν
  field_simp
  ring

theorem balance_scale (ha : 0 < a) (hg : γ < 1) (hs : 0 < s) :
    Real.sqrt (s:ℝ) * (scale s (k a γ))^γ / (s:ℝ)^(ν a) = scale s (k a γ) := by
  have h : 0 < (s:ℝ) := hs
  rw [scale,Real.sqrt_eq_rpow,← Real.rpow_mul h.le,← Real.rpow_add h,← Real.rpow_sub h,
    neg_mul,← sub_eq_add_neg,balance ha hg]

theorem mass_scale (hs : 0 < s) (a γ : ℝ) :
    scale s (massPower a γ) * Real.sqrt (s:ℝ) = scale s (k a γ) := by
  have h : 0 < (s:ℝ) := hs
  rw [scale,scale,massPower,Real.sqrt_eq_rpow,← Real.rpow_add h]
  congr 1
  ring

theorem kernel_scale (hs : 0 < s) {v : ℝ} (hv : v < D) (z : ℝ) :
    heatKernel (D-v) (0-z) = Real.sqrt (s:ℝ) *
      heatKernel ((s:ℝ) * (D-v)) (0-space s z) := by
  have h : 0 < (s:ℝ) := hs
  have h' : 0 < D-v := sub_pos.mpr hv
  have hr := Real.sqrt_pos_of_pos h
  have he : -( (0-space s z) ^ 2) / (2*((s:ℝ)*(D-v))) = -((0-z)^2)/(2*(D-v)) := by
    rw [zero_sub,zero_sub,neg_sq,neg_sq,space,mul_pow,Real.sq_sqrt h.le]
    field_simp
  rw [heatKernel,heatKernel,if_pos h',if_pos (mul_pos h h'),he,
    show 2 * Real.pi * ((s:ℝ) * (D-v)) = (s:ℝ)*(2*Real.pi*(D-v)) by ring,Real.sqrt_mul h.le]
  rw [← mul_assoc,mul_inv_rev,mul_left_comm, mul_inv_cancel₀ hr.ne',mul_one]

/-- X_v(C) = s^(-massPower) X_orig_(r+sv)(sqrt(s) C). -/
def rescaleMeasure (s : ℝ≥0) (a γ : ℝ) (η : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  (scale s (massPower a γ)).toNNReal • η.map (back s)

def Y (X : Paths.Process Ω) (r s : ℝ≥0) (a γ : ℝ) : Paths.Process Ω :=
  fun v ω => rescaleMeasure s a γ (X (time r s v) ω)

def B (X : Paths.Process Ω) (r s : ℝ≥0) (a γ D : ℝ) (v : ℝ≥0) (ω : Ω) :=
  evolve (Y X r s a γ v ω) (D-v) 0

def initial (X : Paths.Process Ω) (r s : ℝ≥0) (a γ D : ℝ) (ω : Ω) :=
  1 + B X r s a γ D 0 ω

theorem initial_ge (X : Paths.Process Ω) (r s : ℝ≥0) (a γ D : ℝ) (ω : Ω) :
    1 ≤ initial X r s a γ D ω :=
  le_add_of_nonneg_right (HeatStart.nonneg _ _ _)

theorem B_eq (X : Paths.Process Ω) (r : ℝ≥0) (a γ : ℝ) (hs : 0 < s)
    {v : ℝ≥0} (hv : (v:ℝ) < D) (ω : Ω) :
    B X r s a γ D v ω = scale s (k a γ) *
      evolve (X (time r s v) ω) (pole r s D - time r s v) 0 := by
  have hp : 0 < Real.sqrt (s:ℝ) := Real.sqrt_pos_of_pos hs
  have he (z : ℝ) : space s (back s z) = z := mul_div_cancel₀ _ hp.ne'
  have hm : Measurable (back s) := by unfold back; fun_prop
  have hc : Continuous (fun z : ℝ => heatKernel (D - v) (0-z)) :=
    (continuous_heatKernel (sub_pos.mpr hv)).comp (continuous_const.sub continuous_id)
  have hh : pole r s D - time r s v = (s:ℝ)*(D-v) := by
    simp only [pole,time,NNReal.coe_add,NNReal.coe_mul]
    ring
  unfold B Y rescaleMeasure evolve
  rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (scale_pos hs _).le,smul_eq_mul,
    integral_map_of_stronglyMeasurable hm hc.stronglyMeasurable,hh,← mass_scale hs a γ,mul_assoc]
  apply congrArg (scale s (massPower a γ) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simpa only [he] using kernel_scale hs hv (back s z)

theorem initial_meas (hx : Adapted F X) (r : ℝ≥0) (hs : 0 < s)
    (a γ : ℝ) (hD : 0 < D) : Measurable[F r] (initial X r s a γ D) := by
  have he : initial X r s a γ D = fun ω => 1 + scale s (k a γ) *
      evolve (X r ω) (pole r s D - r) 0 := by
    funext ω
    rw [initial,B_eq X r a γ hs (v:=0) hD,time_zero]
  rw [he]
  exact measurable_const.add (measurable_const.mul (Absorption.joint_heat.comp
    (f:=fun ω => (X r ω,pole r s D - r,(0:ℝ))) ((hx r).prodMk measurable_const)))

def field (u : Paths.Field Ω) (r s : ℝ≥0) (a γ : ℝ) : Paths.Field Ω :=
  fun v ω z => (scale s (k a γ)).toNNReal * u (time r s v) ω (space s z)

theorem field_eq (u : Paths.Field Ω) (r : ℝ≥0) (hs : 0 < s)
    (a γ : ℝ) (v : ℝ≥0) (ω : Ω) (z : ℝ) :
    (field u r s a γ v ω z : ℝ) =
      scale s (k a γ) * (u (time r s v) ω (space s z) : ℝ) := by
  rw [field,NNReal.coe_mul,Real.coe_toNNReal _ (scale_pos hs _).le]

/-- The scaled scheme keeps the original interval convention, including
    endpoint choices, the empty interval, and the full white-noise line. -/
def zoom (hs : 0 < s) (γ : ℝ) : Scheme a → Scheme a
  | .power => .power
  | .regularized ξ hξ A i b f =>
    .regularized (ξ / (s:ℝ)^(k a γ)) (div_pos hξ (Real.rpow_pos_of_pos hs _))
      (space s ⁻¹' A) (i.preimage_mono (fun _ _ hz =>
        mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)))
      (fun ha => by
        have hb : Continuous (back s) := by unfold back; fun_prop
        apply ((b ha).isCompact_closure.image hb).isBounded.subset
        exact fun z hz => ⟨space s z,subset_closure hz,by
          exact mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (show 0 < (s:ℝ) from hs)).ne'⟩)
      (fun ha => by rw [f ha,preimage_univ])

theorem zoom_amplitude (hs : 0 < s) (c : Scheme a) (γ : ℝ) (u : Paths.Field Ω)
    (r v : ℝ≥0) (ω : Ω) (z : ℝ) :
    (amplitude (zoom hs γ c) γ (field u r s a γ) v ω z : ℝ) =
      (scale s (k a γ))^γ * (amplitude c γ u (time r s v) ω (space s z) : ℝ) := by
  have hc := (scale_pos hs (k a γ)).le
  have hy : 0 ≤ (u (time r s v) ω (space s z) : ℝ) := NNReal.coe_nonneg _
  have hm := Real.rpow_nonneg hc γ
  cases c with
  | power =>
    simp only [zoom,amplitude,Real.coe_toNNReal',field_eq u r hs,Real.mul_rpow hc hy,
      max_eq_left (Real.rpow_nonneg hy γ),
      max_eq_left (mul_nonneg hm (Real.rpow_nonneg hy γ))]
  | regularized ξ hξ A i b f =>
    have hx : ξ / (s:ℝ)^(k a γ) = scale s (k a γ) * ξ := by rw [scale_inv hs]; ring
    by_cases hz : space s z ∈ A
    · simp only [zoom,amplitude,mem_preimage,hz,ite_true,Real.coe_toNNReal',
        field_eq u r hs,hx,← mul_add,Real.mul_rpow hc (add_nonneg hy hξ.le),
        Real.mul_rpow hc hξ.le,← mul_sub]
      rw [mul_max_of_nonneg _ _ hm,mul_zero]
    · simp [zoom,amplitude,hz]

#check @balance_scale
#print axioms balance_scale
#check @kernel_scale
#print axioms kernel_scale
#check @B_eq
#print axioms B_eq
#check @initial_meas
#print axioms initial_meas
#check @zoom_amplitude
#print axioms zoom_amplitude
end Unified.Local16.Window05
end

/- Adapt -/
/-! The filtration and predictable objects are all on the original sample
    space. No enlarged filtration and no auxiliary noise are used. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

open ProbabilityTheory
def segment (F : Filtration ℝ≥0 m) (r s : ℝ≥0) : Filtration ℝ≥0 m :=
  ⟨fun t => F (time r s t),fun _ _ h => F.mono (time_mono r s h),fun t => F.le _⟩

theorem covered (hs : 0 < s) {t : ℝ≥0} (ht : r ≤ t) :
    ∃ v, time r s v = t :=
  ⟨(t-r)/s,by rw [time,mul_div_cancel₀ _ hs.ne',add_tsub_cancel_of_le ht]⟩

theorem time_strict (r : ℝ≥0) (hs : 0 < s) : StrictMono (time r s) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hs) _

theorem translate_stop {τ : Ω → ℝ≥0} (hs : 0 < s)
    (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime F (fun ω => (time r s (τ ω) : WithTop ℝ≥0)) := by
  intro t
  rcases lt_or_ge t r with ht|ht
  · have hz : {ω | (time r s (τ ω) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext ω
      simp only [mem_setOf_eq,WithTop.coe_le_coe,notMem_empty,iff_false]
      exact not_le.mpr (ht.trans_le (le_self_add))
    rw [hz]
    exact @MeasurableSet.empty Ω (F t)
  · obtain ⟨v,rfl⟩ := covered hs ht
    have he := hτ v
    simp only [WithTop.coe_le_coe,(time_strict r hs).le_iff_le] at he ⊢
    exact he

theorem initial_predictable {A : Set Ω} (hA : MeasurableSet[F 0] A) :
    MeasurableSet[F.predictable] ((univ : Set ℝ≥0) ×ˢ A) := by
  have he : (univ : Set ℝ≥0) ×ˢ A = ({⊥} ×ˢ A) ∪ (Ioi ⊥ ×ˢ A) := by
    ext p
    simp only [mem_prod,mem_univ,true_and,mem_union,mem_singleton_iff,mem_Ioi]
    rcases eq_or_lt_of_le (bot_le (a:=p.1)) with h|h
    · simp [h.symm]
    · change 0 < p.1 at h
      simp [h,h.ne']
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod (𝓕:=F) hA).union
    (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=0) hA)

theorem time_predictable (F : Filtration ℝ≥0 m) (r : ℝ≥0) (hs : 0 < s) :
    @Measurable _ _ (segment F r s).predictable F.predictable
      (fun p : ℝ≥0 × Ω => (time r s p.1,p.2)) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (segment F r s).predictable
  apply measurable_generateFrom
  rintro _ (⟨A,hA,rfl⟩|⟨t,A,hA,rfl⟩)
  · rcases eq_or_lt_of_le (bot_le (a:=r)) with hr|hr
    · subst r
      have he : ∀ v, time ⊥ s v = ⊥ ↔ v = ⊥ := by
        intro v
        exact ⟨fun h => (time_strict ⊥ hs).injective (h.trans (time_zero _ _).symm),
          by rintro rfl; exact time_zero _ _⟩
      convert measurableSet_predictable_singleton_bot_prod (𝓕:=segment F ⊥ s)
        (s:=A) (show MeasurableSet[F (time ⊥ s 0)] A by rwa [time_zero]) using 1
      ext p
      simp only [mem_preimage,mem_prod,mem_singleton_iff,he]
    · have hz : (fun p : ℝ≥0 × Ω => (time r s p.1,p.2)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
        ext p
        have hn : time r s p.1 ≠ 0 := (hr.trans_le le_self_add).ne'
        simp [hn]
      rw [hz]
      exact MeasurableSet.empty
  · rcases lt_or_ge t r with ht|ht
    · have h0 : MeasurableSet[segment F r s 0] A := by
        change MeasurableSet[F (time r s 0)] A
        rw [time_zero]
        exact F.mono ht.le _ hA
      convert initial_predictable h0 using 1
      ext p
      have hx : t < time r s p.1 := ht.trans_le le_self_add
      simp [hx]
    · obtain ⟨v,rfl⟩ := covered hs ht
      convert measurableSet_predictable_Ioi_prod (𝓕:=segment F r s) (i:=v) hA using 1
      ext p
      simp only [mem_preimage,mem_prod,mem_Ioi,(time_strict r hs).lt_iff_lt]

theorem field_predictable (hu : Paths.PredictableField F.predictable u)
    (r : ℝ≥0) (hs : 0 < s) (a γ : ℝ) :
    Paths.PredictableField (segment F r s).predictable (field u r s a γ) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := (segment F r s).predictable
  have ht := time_predictable F r hs
  have hm : Measurable (space s) := by unfold space; fun_prop
  exact measurable_const.mul (Measurable.comp hu (ht.prodMap hm))

/-- A test on the segment is sent back to physical coordinates and divided
    by s^(3/(2 alpha)). Integration is always against the same W or N. -/
def restore (r s δ : ℝ≥0) (a : ℝ) (G : ℝ≥0 → Ω → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if t ∈ Ioc r (time r s δ) then G ((t-r)/s) ω (back s y) / (s:ℝ)^(ν a) else 0

def pulled [F.IsComplete P] [F.IsRightContinuous] (L : Driver P F a) (r s δ : ℝ≥0) (G : ℝ≥0 → Ω → ℝ → ℝ)
    (J : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ I, Integral L (restore r s δ a G) I ∧
    ∀ ω, ∀ q ≤ δ, J q ω = I (time r s q) ω

def test (hs : 0 < s) (c : Scheme a) (γ D : ℝ) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (r : ℝ≥0) (τ : Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) (z : ℝ) :=
  if 0 < v ∧ v ≤ τ ω then
    heatKernel (D-v) (0-z) * (amplitude (zoom hs γ c) γ (field u r s a γ) v ω z : ℝ)
      / initial X r s a γ D ω else 0

theorem test_pred (hx : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (hs : 0 < s) (c : Scheme a) (γ : ℝ) (hD : 0 < D)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime (segment F r s) (fun ω => (τ ω : WithTop ℝ≥0))) :
    PredictableField (segment F r s) (test hs c γ D X u r τ) := by
  let G := segment F r s
  letI : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
  have hm : Measurable[G 0] (initial X r s a γ D) := by
    change Measurable[F (time r s 0)] _
    rw [time_zero]
    exact initial_meas hx r hs a γ hD
  have h0 : Measurable (fun p : ℝ≥0 × Ω => initial X r s a γ D p.2) := by
    intro A hA
    change MeasurableSet ((fun p : ℝ≥0 × Ω => p.2) ⁻¹' (initial X r s a γ D ⁻¹' A))
    rw [show (fun p : ℝ≥0 × Ω => p.2) ⁻¹' (initial X r s a γ D ⁻¹' A) =
        univ ×ˢ (initial X r s a γ D ⁻¹' A) by ext; simp]
    exact initial_predictable (hm hA)
  have hφ : Measurable (fun p : ℝ≥0 × ℝ => heatKernel (D-p.1) (0-p.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
    fun_prop
  have hp := predictable_integrand (amplitude_pred (zoom hs γ c) γ
    (field_predictable hu r hs a γ)) 1 hφ
  have ht : MeasurableSet {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ τ p.2} := by
    simpa only [WithTop.coe_le_coe] using predictable_stochasticInterval hτ
  unfold PredictableField at hp ⊢
  simp only [integrand,Real.rpow_one] at hp
  exact Measurable.ite (measurable_fst (β:=ℝ) ht) (hp.div (h0.comp measurable_fst))
    measurable_const

def stopped (r : ℝ≥0) (σ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if r < t ∧ t ≤ σ ω then H t ω y else 0

def weight (X : Paths.Process Ω) (r s : ℝ≥0) (a γ D : ℝ) (ω : Ω) :=
  scale s (k a γ) / initial X r s a γ D ω

theorem restore_test (ha : 0 < a) (hg : γ < 1) (hs : 0 < s) (hD : (δ:ℝ) < D)
    (c : Scheme a) (X : Paths.Process Ω) (u : Paths.Field Ω) (r : ℝ≥0)
    (τ : Ω → ℝ≥0) :
    restore r s δ a (test hs c γ D X u r τ) =
      fun t ω y => weight X r s a γ D ω *
        stopped r (fun ω => time r s (τ ω))
          (raw (amplitude c γ u) (time r s δ) (pole r s D) 0) t ω y := by
  funext t ω y
  by_cases hr : r < t
  · obtain ⟨v,rfl⟩ := covered hs hr.le
    have hv : 0 < v := (time_strict r hs).lt_iff_lt.mp (by rwa [time_zero])
    have ht := lt_of_le_of_lt (show 0 ≤ r from bot_le) hr
    have he : (time r s v - r) / s = v := by rw [time,add_tsub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
    have hx : space s (back s y) = y := mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hs).ne'
    by_cases hu : v ≤ δ
    · have hd : (v:ℝ) < D := lt_of_le_of_lt (show (v:ℝ) ≤ δ from hu) hD
      have hp : pole r s D - time r s v = (s:ℝ)*(D-v) := by
        simp only [pole,time,NNReal.coe_add,NNReal.coe_mul]; ring
      by_cases hv' : v ≤ τ ω
      · simp only [restore,test,he,mem_Ioc,hr,ht,(time_strict r hs).le_iff_le,hu,hv,hv',
          and_self,if_true,stopped,raw,integrand,onTime,indicator_of_mem
            (show time r s v ∈ Ioc 0 (time r s δ) from ⟨ht,time_mono r s hu⟩),
          MildKernel.φ,Real.rpow_one,zoom_amplitude hs,kernel_scale hs hd,hx,hp,weight]
        conv_rhs => rw [← balance_scale ha hg hs]
        ring
      · simp [restore,test,he,hr,(time_strict r hs).le_iff_le,hu,hv',stopped]
    · simp [restore,hr,(time_strict r hs).le_iff_le,hu,stopped,raw,integrand,onTime,
        indicator,mem_Ioc]
  · simp [restore,stopped,hr]

#check @translate_stop
#print axioms translate_stop
#check @field_predictable
#print axioms field_predictable
#check @test_pred
#print axioms test_pred
#check @restore_test
#print axioms restore_test
end Unified.Local16.Window05
end

/- Density -/
/-! Transfer the product-a.e. left density. There is no density assertion
    at a deterministic restart time and no pointwise null-set selection. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

theorem back_cont (s : ℝ≥0) : Continuous (back s) := by unfold back; fun_prop

theorem density_change (hs : 0 < s) (a γ : ℝ) (η : FiniteMeasure ℝ)
    (g : ℝ → ℝ≥0) (hg : Measurable g)
    (h : η.toMeasure = Paths.densityMeasure g) :
    (rescaleMeasure s a γ η).toMeasure =
      Paths.densityMeasure (fun z => (scale s (k a γ)).toNNReal * g (space s z)) := by
  have hp : 0 < Real.sqrt (s:ℝ) := Real.sqrt_pos_of_pos hs
  have hb := (back_cont s).measurable
  have hc : Measurable (space s) := by unfold space; fun_prop
  have hi (z : ℝ) : back s (space s z) = z := mul_div_cancel_left₀ _ hp.ne'
  have hm : ENNReal.ofReal (Real.sqrt (s:ℝ)) • Measure.map (space s) volume = volume := by
    change ENNReal.ofReal (Real.sqrt (s:ℝ)) •
      Measure.map (fun x : ℝ => Real.sqrt (s:ℝ) * x) volume = volume
    simpa only [abs_of_pos hp] using Real.smul_map_volume_mul_left hp.ne'
  have hM : (↑(scale s (massPower a γ)).toNNReal : ℝ≥0∞) *
      ENNReal.ofReal (Real.sqrt (s:ℝ)) = ↑(scale s (k a γ)).toNNReal := by
    change ENNReal.ofReal (scale s (massPower a γ)) * ENNReal.ofReal (Real.sqrt (s:ℝ)) =
      ENNReal.ofReal (scale s (k a γ))
    rw [← ENNReal.ofReal_mul (scale_pos hs _).le,mass_scale hs]
  ext A hA
  rw [rescaleMeasure,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_map,
    Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Measure.map_apply hb hA,h]
  unfold Paths.densityMeasure
  rw [withDensity_apply _ (hb hA),withDensity_apply _ hA,
    ← lintegral_indicator (hb hA),← lintegral_indicator hA]
  conv_lhs => arg 2; rw [← hm]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map ((hg.coe_nnreal_ennreal).indicator (hb hA)) hc,
    ← mul_assoc,hM,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A <;> simp [indicator,hi,hz]

theorem time_ac (r : ℝ≥0) (hs : 0 < s) :
    QuasiMeasurePreserving (fun v : ℝ => (r:ℝ) + (s:ℝ)*v)
      (volume.restrict (Ioi (0:ℝ))) (volume.restrict (Ioi (0:ℝ))) := by
  have h : 0 < (s:ℝ) := hs
  have hm : QuasiMeasurePreserving (fun v : ℝ => (s:ℝ)*v) volume volume := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable,?_⟩
    rw [Real.map_volume_mul_left h.ne']
    exact Measure.smul_absolutelyContinuous
  have ha : QuasiMeasurePreserving (fun v : ℝ => (r:ℝ)+v) volume volume := by
    refine ⟨(measurable_const.add measurable_id).aemeasurable,?_⟩
    rw [map_add_left_eq_self]
  exact (ha.comp hm).restrict (fun _ hv => add_pos_of_nonneg_of_pos r.val_nonneg
    (mul_pos h (show (0:ℝ) < _ from hv)))

theorem Y_left (hs : 0 < s) (r : ℝ≥0) (a γ : ℝ) {ω : Ω}
    (hx : IsCadlag (fun t => X t ω)) {v : ℝ≥0} (hv : 0 < v) :
    Function.leftLim (fun t => Y X r s a γ t ω) v =
      rescaleMeasure s a γ (Function.leftLim (fun t => X t ω) (time r s v)) := by
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hv⟩
  have hm : Continuous (rescaleMeasure s a γ) :=
    (FiniteMeasure.continuous_map (back_cont s)).const_smul (scale s (massPower a γ)).toNNReal
  have ht : Continuous (time r s) := by unfold time; fun_prop
  have hu : Tendsto (time r s) (𝓝[<] v) (𝓝[<] (time r s v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ht.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => time_strict r hs h⟩
  exact leftLim_eq_of_tendsto ((hm.tendsto _).comp
    ((hx.tendsto_nhdsLT_leftLim _).comp hu))

theorem field_left (data : Paths.WeakData P F a μ X u)
    (r : ℝ≥0) (hs : 0 < s) (γ : ℝ) :
    Paths.RepresentsLeft P (Y X r s a γ) (field u r s a γ) := by
  have he := ((QuasiMeasurePreserving.id P).prodMap (time_ac r hs)).ae data.leftDensity
  have h1 : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), 0 < v := ae_restrict_mem measurableSet_Ioi
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae data.cadlag,
    Measure.quasiMeasurePreserving_snd.ae h1] with p hp hx hv
  have hv' := Real.toNNReal_pos.mpr hv
  have heq : ((r:ℝ) + (s:ℝ)*p.2).toNNReal = time r s p.2.toNNReal := by
    apply NNReal.eq
    change (((r:ℝ) + (s:ℝ)*p.2).toNNReal : ℝ) = (time r s p.2.toNNReal : ℝ)
    have hz : 0 ≤ (r:ℝ) + (s:ℝ)*p.2 := add_nonneg r.val_nonneg (mul_nonneg s.val_nonneg hv.le)
    rw [Real.coe_toNNReal _ hz,time,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hv.le]
  change (Function.leftLim (fun t => X t p.1) ((r:ℝ)+(s:ℝ)*p.2).toNNReal).toMeasure =
    Paths.densityMeasure (u ((r:ℝ)+(s:ℝ)*p.2).toNNReal p.1) at hp
  rw [heq] at hp
  rw [Y_left hs r a γ hx hv']
  have hg : Measurable (u (time r s p.2.toNNReal) p.1) := by
    exact (SHEClosed.Joint.predictable_measurable F data.predictable).comp
      (show Measurable (fun z : ℝ => ((time r s p.2.toNNReal,p.1),z)) by fun_prop)
  exact density_change hs a γ _ _ hg hp

#check @density_change
#print axioms density_change
#check @time_ac
#print axioms time_ac
#check @Y_left
#print axioms Y_left
#check @field_left
#print axioms field_left
end Unified.Local16.Window05
end

/- Marked -/
/-! The multiplier and the stopping rule for the original compensator.
    Use bounded-window approximants before inserting the multiplier,
    since clipping the value of the integrand need not commute with it. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Original05 Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

open ProbabilityTheory
variable [F.IsComplete P] [F.IsRightContinuous]
  {σ : Ω → ℝ≥0} {Z : Ω → ℝ} {C : ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem past_pred (hZ : Measurable[F r] Z) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => if r < p.1 then Z p.2 else 0) := by
  intro A hA
  have hm := measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=r) (hZ hA)
  by_cases ha : 0 ∈ A
  · convert hm.union (measurableSet_predictable_Ioi_prod (𝓕:=F) (i:=r)
      (s:=univ) MeasurableSet.univ).compl using 1
    ext p
    by_cases hp : r < p.1 <;> simp [hp,ha]
  · convert hm using 1
    ext p
    by_cases hp : r < p.1 <;> simp [hp,ha]

namespace Jump
variable {α : Stable.Index} {N : MarkedPRM α P F} {g : Ω × Stable.Point → ℝ}

def weightAt (r : ℝ≥0) (σ : Ω → ℝ≥0) (Z : Ω → ℝ) (z : Ω × Stable.Point) :=
  if r < z.2.1 ∧ z.2.1 ≤ σ z.1 then Z z.1 else 0

theorem pred (hZ : Measurable[F r] Z)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    MarkedPredictable F (weightAt r σ Z) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : MarkedPredictable F (fun z => if r < z.2.1 then Z z.1 else 0) :=
    (past_pred hZ).comp measurable_fst
  have he : weightAt r σ Z = Stable.stopped (fun ω => (σ ω : WithTop ℝ≥0))
      (fun z => if r < z.2.1 then Z z.1 else 0) := by
    funext z
    simp only [weightAt,Stable.stopped,untilSet,indicator,mem_setOf_eq,WithTop.coe_le_coe]
    have : 0 ≤ r := bot_le
    split_ifs <;> grind
  rw [he]
  exact h.stopped hσ

theorem norm_le (hc : 1 ≤ C) (hb : ∀ ω, |Z ω| ≤ C) (r : ℝ≥0) (σ : Ω → ℝ≥0)
    (z : Ω × Stable.Point) : ‖weightAt r σ Z z‖ ≤ C := by
  unfold weightAt
  split
  · exact hb _
  · rw [norm_zero]; exact zero_le_one.trans hc

theorem cost_le {x y : ℝ} (hc : 1 ≤ C) (hx : ‖x‖ ≤ C) :
    cost (x * y) ≤ (ENNReal.ofReal C)^2 * cost y := by
  have hx' : ‖x‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    simpa using ENNReal.ofReal_le_ofReal hc
  unfold cost
  rw [enorm_mul,mul_pow,mul_min_of_nonneg _ _ zero_le]
  exact min_le_min (mul_le_mul_left (pow_le_pow_left₀ zero_le hx' 2) _)
    (mul_le_mul_left (hx'.trans (le_self_pow₀ h1 (by norm_num))) _)

private theorem mul_approx (p : MarkedPredictable F g)
    (hZ : Measurable[F r] Z) (hc : 1 ≤ C) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (α : Stable.Index) :
    Approx α F (weightAt r σ Z * g)
      (fun n => weightAt r σ Z * trunc (exhaustion α) Nat.cast g n) := by
  have hu := canonical p α
  refine ⟨fun n => ?_,fun n z => ?_,fun z => ?_⟩
  · obtain ⟨B,hB⟩ := (hu.finite n).bounded
    obtain ⟨A,hA⟩ := (hu.finite n).support
    refine ⟨Measurable.mul (pred hZ hσ) (hu.finite n).pred,⟨C*B,fun z => ?_⟩,
      ⟨A,fun z hz => by simp only [Pi.mul_apply,hA z hz,mul_zero]⟩⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (norm_le hc hb r σ z) (hB z) (norm_nonneg _) (zero_le_one.trans hc)
  · simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (hu.dom n z) (abs_nonneg _)
  · exact tendsto_const_nhds.mul (hu.lim z)

private theorem value_weight (N : MarkedPRM α P F) (g : Ω × Stable.Point → ℝ)
    (hz : ∀ z, z.2.1 ≤ r → g z = 0) (Z : Ω → ℝ) (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    N.value (weightAt r σ Z * g) t ω = Z ω * N.value g (min t (σ ω)) ω := by
  let S := {q : Stable.Point | q.1 ≤ σ ω}
  have hs : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have he : (fun q => (weightAt r σ Z * g) (ω,q)) =
      fun q => Z ω * S.indicator (fun p => g (ω,p)) q := by
    funext q
    by_cases hq : r < q.1
    · by_cases hv : q.1 ≤ σ ω <;> simp [weightAt,S,hq,hv]
    · simp [indicator,hz (ω,q) (le_of_not_gt hq)]
  have he' : S ∩ {q : Stable.Point | q.1 ≤ t} =
      {q : Stable.Point | q.1 ≤ min t (σ ω)} := by
    ext q; simp [S,le_min_iff,and_comm]
  unfold MarkedPRM.value Stable.raw
  rw [he,mul_sub]
  simp only [integral_const_mul,integral_indicator hs,Measure.restrict_restrict hs,he']


theorem mul_stop (j : Compensated N g I)
    (hz : ∀ z, z.2.1 ≤ r → g z = 0)
    (hZ : Measurable[F r] Z) (hc : 1 ≤ C) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    Compensated N (weightAt r σ Z * g) (fun t ω => Z ω * I (min t (σ ω)) ω) := by
  let u := trunc (exhaustion α) Nat.cast g
  have hu := canonical j.predictable α
  have he (n) (z : Ω × Stable.Point) (hv : z.2.1 ≤ r) : u n z = 0 :=
    abs_nonpos_iff.mp ((hu.dom n z).trans (by rw [hz z hv,abs_zero]))
  have hp : MarkedPredictable F (weightAt r σ Z * g) :=
    Measurable.mul (pred hZ hσ) j.predictable
  have hl : LocalCost α P (weightAt r σ Z * g) := by
    intro T
    filter_upwards [j.localCost T] with ω hw
    unfold spent at *
    apply lt_of_le_of_lt _ (ENNReal.mul_lt_top
      (show (ENNReal.ofReal C)^2 < ∞ by finiteness) hw)
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono (fun q => cost_le hc (norm_le hc hb r σ (ω,q)))
  apply IsIntegral.compensated _ hp hl
  apply (N.approx_iff hl hp (mul_approx j.predictable hZ hc hb hσ α) _).mp
  intro T ε hε
  have hC : 0 < C := zero_lt_one.trans_le hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((N.canonical_iff g _).mpr j.isIntegral T (ε/C) (div_pos hε hC))
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  rintro ω ⟨t,ht,h⟩
  refine ⟨min t (σ ω),(min_le_left ..).trans ht,?_⟩
  rw [value_weight N (u n) (he n),← mul_sub,abs_mul] at h
  exact (div_lt_iff₀' hC).mpr (h.trans_le (mul_le_mul_of_nonneg_right (hb ω) (abs_nonneg _)))

theorem physical (j : Compensated N g I)
    (hZ : Measurable[F r] Z) (hc : 1 ≤ C) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    Compensated N (weightAt r σ Z * g)
      (fun t ω => Z ω * (I (min t (σ ω)) ω - I (min r (min t (σ ω))) ω)) := by
  have hx : ∀ z : Ω × Stable.Point, z.2.1 ≤ r →
      (futureSet r univ).indicator g z = 0 := by
    intro z hz
    have hn : z ∉ futureSet r (univ : Set Ω) := fun h => hz.not_gt h.1
    exact indicator_of_notMem hn _
  have he : weightAt r σ Z * g = weightAt r σ Z * (futureSet r univ).indicator g := by
    funext z
    by_cases hz : r < z.2.1 <;> simp [weightAt,futureSet,hz]
  rw [he]
  exact mul_stop (j.after r) hx hZ hc hb hσ
end Jump

#check @Jump.mul_stop
#print axioms Jump.mul_stop
#check @Jump.physical
#print axioms Jump.physical
end Unified.Local16.Window05
end

/- White -/
/-! Multiplication by an F_r-measurable bounded variable, over a genuine
    future window. The grid and the isometry refer to the original W. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Original05 Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

open ProbabilityTheory
namespace White
variable {σ : Ω → ℝ≥0} {Z : Ω → ℝ} {C : ℝ} {I : ℝ≥0 → Ω → ℝ}
  {H K : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)

private theorem mem_mul {A : Type*} [MeasurableSpace A] {ρ : Measure A} {f z : A → ℝ}
    (hf : MemLp f 2 ρ) (hz : Measurable z) (hb : ∀ x, |z x| ≤ C) :
    MemLp (fun x => z x * f x) 2 ρ := by
  refine (hf.const_mul C).mono (hz.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self C)) (abs_nonneg _)

private theorem tendsto_mul {A : Type*} [MeasurableSpace A] {ρ : Measure A}
    {f g : ℕ → Lp ℝ 2 ρ} {x y : Lp ℝ 2 ρ} {z : A → ℝ}
    (hb : ∀ p, |z p| ≤ C) (hx : Tendsto f atTop (𝓝 x))
    (h : ∀ n, ∀ᵐ p ∂ρ, g n p = z p * f n p)
    (he : ∀ᵐ p ∂ρ, y p = z p * x p) : Tendsto g atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
  have hh := hx.const_mul C
  rw [mul_zero] at hh
  apply squeeze_zero (fun _ => norm_nonneg _) _ hh
  intro n
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h n,he,Lp.coeFn_sub (g n) y,Lp.coeFn_sub (f n) x] with p hn hy hk hl
  rw [hk,hl,Pi.sub_apply,Pi.sub_apply,hn,hy,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

private def gridMul (R : GridRep P F) (hr : ∀ i, r ≤ R.grid.left i)
    (hZ : Measurable[F r] Z) (hb : ∀ ω, |Z ω| ≤ C) : GridRep P F :=
  ⟨R.count,R.grid,fun i =>
    { count := (R.data i).count
      cell := (R.data i).cell
      coeff := fun j ω => Z ω * (R.data i).coeff j ω
      measurable := fun j => (hZ.mono (F.mono (hr i)) le_rfl).mul ((R.data i).measurable j)
      squareIntegrable := fun j => mem_mul ((R.data i).squareIntegrable j)
        (hZ.mono (F.le r) le_rfl) hb }⟩

private theorem grid_eq (R : GridRep P F) (hr : ∀ i, r ≤ R.grid.left i)
    (hZ : Measurable[F r] Z) (hb : ∀ ω, |Z ω| ≤ C) :
    (∀ᵐ z ∂(volume.prod (P.prod volume)), (gridMul R hr hZ hb).field z =
      Z z.2.1 * R.field z) ∧
    (∀ᵐ ω ∂P, (gridMul R hr hZ hb).value W ω = Z ω * R.value W ω) := by
  let V := gridMul R hr hZ hb
  constructor
  · filter_upwards [(R.grid.field_memLp R.data).coeFn_toLp,
      (V.grid.field_memLp V.data).coeFn_toLp] with z h k
    change (V.grid.field_memLp V.data).toLp _ z = Z z.2.1 * (R.grid.field_memLp R.data).toLp _ z
    rw [k,h]
    simp only [V,gridMul,ElementaryGrid.productField,ElementaryGrid.field,
      ElementarySlab.spatial,Finset.mul_sum,indicator]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : z.1 ∈ Ioc (R.grid.left i : ℝ) (R.grid.right i : ℝ)
    · simp only [hi,ite_true,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z.2.2 ∈ ((R.data i).cell j).carrier <;> simp [hj]
    · simp [hi]
  · filter_upwards [(R.grid.memLp_integral R.data W).coeFn_toLp,
      (V.grid.memLp_integral V.data W).coeFn_toLp] with ω h k
    change (V.grid.memLp_integral V.data W).toLp _ ω =
      Z ω * (R.grid.memLp_integral R.data W).toLp _ ω
    rw [k,h]
    simp only [V,gridMul,ElementaryGrid.integral,ElementarySlab.integral,
      blockIntegral,Finset.mul_sum,mul_assoc]
    rfl

private theorem weighted_l2 (h : PredictableField F H)
    (hf : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume)))
    (hk : PredictableField F K)
    (kf : MemLp (zeroExtendField K) 2 (volume.prod (P.prod volume)))
    (hZ : Measurable[F r] Z) (hb : ∀ ω, |Z ω| ≤ C)
    (he : ∀ t ω x, K t ω x = if r < t then Z ω * H t ω x else 0)
    {t : ℝ≥0} (ht : r ≤ t) :
    ∀ᵐ ω ∂P, integralUpTo W hk kf t ω =
      Z ω * (integralUpTo W h hf t ω - integralUpTo W h hf r ω) := by
  let inc := Submodule.inclusion (elementarySubspace P F).le_topologicalClosure
  let y : (elementarySubspace P F).topologicalClosure :=
    ⟨_,(h.timeWindow r t).mem_closure (timeWindow_memLp hf r t)⟩
  let x : (elementarySubspace P F).topologicalClosure :=
    ⟨_,(hk.timeWindow 0 t).mem_closure (timeWindow_memLp kf 0 t)⟩
  obtain ⟨R,hr,hl⟩ := exists_window_grid_limit W h hf r t ht
  have hy : Tendsto (fun n => inc (R n).element) atTop (𝓝 y) := by
    apply (closureIntegral W).isometry.isEmbedding.tendsto_nhds_iff.mpr
    simp only [Function.comp_def,inc,closureIntegral_grid]
    exact hl
  let V (n : ℕ) := gridMul (R n) (fun i => (hr n i).1) hZ hb
  have hg (n : ℕ) := grid_eq W (R n) (fun i => (hr n i).1) hZ hb
  have hx : Tendsto (fun n => (V n).field) atTop (𝓝 x.val) := by
    have hh : Tendsto (fun n => (R n).field) atTop (𝓝 y.val) := tendsto_subtype_rng.mp hy
    apply tendsto_mul (z:=fun p => Z p.2.1) (fun p => hb _) hh (fun n => (hg n).1)
    filter_upwards [(timeWindow_memLp kf 0 t).coeFn_toLp,
      (timeWindow_memLp hf r t).coeFn_toLp] with p hp hq
    change (timeWindow_memLp kf 0 t).toLp _ p =
      Z p.2.1 * (timeWindow_memLp hf r t).toLp _ p
    rw [hp,hq]
    have : 0 ≤ r := bot_le
    simp only [zeroExtendField,timeWindow,he,mem_Ioc]
    split_ifs <;> first | rfl | grind [mul_zero]
  have hx' : Tendsto (fun n => inc (V n).element) atTop (𝓝 x) := tendsto_subtype_rng.mpr hx
  have hx'' : Tendsto (fun n => (V n).value W) atTop (𝓝 (closureIntegral W x)) := by
    have hh := (closureIntegral W).continuous.continuousAt.tendsto.comp hx'
    simpa only [Function.comp_def,inc,closureIntegral_grid] using hh
  have hz := mem_mul (Lp.memLp (closureIntegral W y)) (hZ.mono (F.le _) le_rfl) hb
  have hz' : Tendsto (fun n => (V n).value W) atTop (𝓝 (hz.toLp _)) :=
    tendsto_mul hb hl (fun n => (hg n).2) hz.coeFn_toLp
  have ee := tendsto_nhds_unique hx'' hz'
  have hd : closureIntegral W y = integralUpTo W h hf t - integralUpTo W h hf r :=
    (integralUpTo_sub W h hf ht).symm
  change ∀ᵐ ω ∂P, closureIntegral W x ω = _
  rw [ee]
  filter_upwards [hz.coeFn_toLp,Lp.coeFn_sub (integralUpTo W h hf t) (integralUpTo W h hf r)]
    with ω hω hh
  rw [hω,hd,hh,Pi.sub_apply]

def weighted (H : ℝ≥0 → Ω → ℝ → ℝ) (r : ℝ≥0) (σ : Ω → ℝ≥0) (Z : Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) := Z ω * stopped r σ H t ω y

theorem pred [F.IsRightContinuous] (h : PredictableField F H)
    (hZ : Measurable[F r] Z) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    PredictableField F (weighted H r σ Z) := by
  letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField
  convert ((past_pred hZ).comp (measurable_fst (β:=ℝ))).mul (h.stopField hσ) using 1
  funext p
  simp only [weighted,stopped,Function.comp_apply,stopField,WithTop.coe_le_coe,Pi.mul_apply]
  by_cases he : r < p.1.1
  · simp [he,(show 0 < p.1.1 from lt_of_le_of_lt bot_le he)]
  · simp [he]

theorem local_sq (hl : LocallySquareIntegrable P H) (r : ℝ≥0) (σ : Ω → ℝ≥0) (Z : Ω → ℝ) :
    LocallySquareIntegrable P (weighted H r σ Z) := by
  intro t
  filter_upwards [hl t] with ω hw
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show ‖Z ω ^ 2‖ₑ ≠ ∞ by finiteness) hw) ?_
  unfold pathEnergy spatialEnergy
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  simp only [weighted,stopped,mul_pow,enorm_mul]
  split <;> simp

variable [F.IsComplete P] [F.IsRightContinuous]

private theorem weight_at (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hZ : Measurable[F r] Z) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) {t : ℝ≥0} (ht : r ≤ t) :
    ∀ᵐ ω ∂P, localIntegral W (pred h hZ hσ) (local_sq hl r σ Z) t ω =
      Z ω * (localIntegral W h hl (min t (σ ω)) ω -
        localIntegral W h hl (min r (σ ω)) ω) := by
  let K := weighted H r σ Z
  have p := pred h hZ hσ
  have l := local_sq hl r σ Z
  let ρ := fun n => energyStop H n
  have hn (n : ℕ) := h.isStoppingTime_energyStop n
  have hK (n : ℕ) : MemLp (zeroExtendField (stopField (ρ n) K)) 2
      (volume.prod (P.prod volume)) := by
    have hz : Measurable (fun z : ℝ × Ω × ℝ => Z z.2.1) :=
      (hZ.mono (F.le r) le_rfl).comp measurable_snd.fst
    refine (mem_mul (h.memLp_energyStop (P:=P) n) hz (fun z => hb _)).mono
      ((p.stopField (hn n)).measurable_zeroExtend.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [zeroExtendField,K,weighted,stopped,stopField,ρ]
    split_ifs <;> simp <;> positivity
  have hY := (localIntegral_spec W h hl).1
  have hE (n) := weighted_l2 W ((h.stopField (hn n)).stopField hσ)
    (stopField_memLp hσ (h.memLp_energyStop n)) (p.stopField (hn n)) (hK n)
    hZ hb (fun v ω y => by
      simp only [K,weighted,stopped,stopField,WithTop.coe_le_coe,ρ]
      split_ifs <;> simp_all <;> grind) ht
  have hT (n) (v : ℝ≥0) := integralUpTo_stopped_ae W (h.stopField (hn n))
    (h.memLp_energyStop n) hσ (hY.2 n) (stop_cont hY.1 _) v
  filter_upwards [(hl.isLocalizingSequence h).tendsto_top,ae_all_iff.mpr hE,
    ae_all_iff.mpr fun n => hT n t,ae_all_iff.mpr fun n => hT n r,
    ae_all_iff.mpr fun n => localIntegral_agrees_stop W p l (hn n) (hK n) t]
    with ω hw he hx hy hz
  obtain ⟨n,hn'⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
  rw [hz n hn'.le,he n,hx n,hy n]
  have hcut (v : ℝ≥0) (hv : v ≤ t) :
      stoppedProcess (stoppedProcess (localIntegral W h hl) (ρ n))
          (fun ω => (σ ω : WithTop ℝ≥0)) v ω =
        localIntegral W h hl (min v (σ ω)) ω := by
    have hk : ((min v (σ ω) : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω :=
      (WithTop.coe_le_coe.mpr ((min_le_left ..).trans hv)).trans hn'.le
    exact (show stoppedProcess (stoppedProcess (localIntegral W h hl) (ρ n))
        (fun ω => (σ ω : WithTop ℝ≥0)) v ω =
        stoppedProcess (localIntegral W h hl) (ρ n) (min v (σ ω)) ω by
          simp only [stoppedProcess,← WithTop.coe_min]; rfl).trans (stoppedProcess_eq_of_le hk)
  rw [hcut t le_rfl,hcut r ht]

theorem all_times (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hZ : Measurable[F r] Z) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, ∀ t, r ≤ t → localIntegral W (pred h hZ hσ) (local_sq hl r σ Z) t ω =
      Z ω * (localIntegral W h hl (min t (σ ω)) ω -
        localIntegral W h hl (min r (σ ω)) ω) := by
  filter_upwards [ae_all_iff.mpr fun n => weight_at W h hl hZ hb hσ
    (le_max_left r (denseSeq ℝ≥0 n))] with ω he t ht
  have hy := (localIntegral_spec W h hl).1.1 ω
  have hx := (localIntegral_spec W (pred h hZ hσ) (local_sq hl r σ Z)).1.1 ω
  have hm : Continuous (fun t => max r t) := continuous_const.max continuous_id
  have hh := (denseRange_denseSeq ℝ≥0).equalizer (hx.comp hm)
    ((continuous_const (y:=Z ω)).mul ((hy.comp (hm.min (continuous_const (y:=σ ω)))).sub
      (continuous_const (y:=localIntegral W h hl (min r (σ ω)) ω)))) (funext he)
  simpa only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply,max_eq_right ht] using congrFun hh t

end White
#check @White.all_times
#print axioms White.all_times
end Unified.Local16.Window05
end

/- Main -/
/-! V8 regularized-backward-increment-proof. Only deterministic r, s, delta
    and D are used in constructing the primitive. The original compensation
    is preserved when the event is transported to Q. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
namespace Unified.Local16.Window05
open ClockRoot Original05 Gaussian Stable Mild HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u b : Paths.Field Ω}
  {a γ : ℝ} {L : Driver P F a} {c : Scheme a} {T r s δ : ℝ≥0} {R x D : ℝ}

open ProbabilityTheory
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable [F.IsComplete P] [F.IsRightContinuous]
  {σ τ : Ω → ℝ≥0} {Z : Ω → ℝ} {C : ℝ} {I : ℝ≥0 → Ω → ℝ}
  {H : ℝ≥0 → Ω → ℝ → ℝ}

theorem original_inputs (h : SchemePath L c γ μ X u) :
    0 < a ∧ γ < 1 ∧ Paths.WeakData P F a μ X u := by
  cases L with
  | white W =>
    change WhitePath W c γ μ X u at h
    exact ⟨by norm_num,h.range.2,h.data⟩
  | @marked α N =>
    change MarkedPath N c γ μ X u at h
    exact ⟨zero_lt_one.trans α.property.1,h.range.2,h.data⟩

/-- The past factor and the two endpoints are now inside the actual
    integrand in both branches. -/
theorem weighted_interval (hi : Integral L H I)
    (hZ : Measurable[F r] Z) (hc : 1 ≤ C) (hb : ∀ ω, |Z ω| ≤ C)
    (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (hr : ∀ ω, r ≤ σ ω) :
    ∃ M, Integral L (fun t ω y => Z ω * stopped r σ H t ω y) M ∧
      ∀ᵐ ω ∂P, ∀ t ≥ r, M t ω = Z ω * (I (min t (σ ω)) ω - I r ω) := by
  cases L with
  | white W =>
    obtain ⟨p,l,e⟩ := hi
    let K := localIntegral W (White.pred p hZ hσ) (White.local_sq l r σ Z)
    refine ⟨fun t ω => Real.sqrt 2 * K t ω,
      ⟨White.pred p hZ hσ,White.local_sq l r σ Z,ae_of_all _ (fun _ _ => rfl)⟩,?_⟩
    filter_upwards [White.all_times W p l hZ hb hσ,e] with ω hw he t ht
    dsimp only [K]
    rw [hw t ht,min_eq_left (hr ω),he,he]
    ring
  | marked N =>
    have hj := Jump.physical (N:=N)
      (g:=fun z => H z.2.1 z.1 z.2.2.1 * max z.2.2.2 0) (I:=I) hi hZ hc hb hσ
    refine ⟨fun t ω => Z ω * (I (min t (σ ω)) ω - I (min r (min t (σ ω))) ω),?_,?_⟩
    · unfold Integral
      convert hj using 1
      funext z
      simp only [Jump.weightAt,Pi.mul_apply,stopped]
      split <;> ring
    · exact ae_of_all _ fun ω t ht => by
        dsimp only
        rw [min_eq_left (le_min ht (hr ω))]

def Reads (X : Paths.Process Ω) (r s δ : ℝ≥0) (a γ D : ℝ) (τ : Ω → ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ q ≤ δ, (B X r s a γ D (min q (τ ω)) ω - B X r s a γ D 0 ω) /
    initial X r s a γ D ω = J q ω

theorem transfer_reads (X : Paths.Process Ω) {J : ℝ≥0 → Ω → ℝ}
    (hs : 0 < s) (hD : (δ:ℝ) < D)
    (he : ∀ᵐ ω ∂P, ∀ t ≤ time r s δ,
      evolve (X t ω) (pole r s D - t) 0 = evolve μ (pole r s D) 0 + I t ω)
    (hj : ∀ᵐ ω ∂P, ∀ t ≥ r, J t ω = weight X r s a γ D ω *
      (I (min t (time r s (τ ω))) ω - I r ω)) :
    ∀ᵐ ω ∂P, Reads X r s δ a γ D τ (fun q => J (time r s q)) ω := by
  filter_upwards [he,hj] with ω hy hw q hq
  have h1 := (min_le_left q (τ ω)).trans hq
  have h2 : ((min q (τ ω)):ℝ) < D := lt_of_le_of_lt (NNReal.coe_le_coe.mpr h1) hD
  have h0 : ((0:ℝ≥0):ℝ) < D := lt_of_le_of_lt δ.val_nonneg hD
  have hf : r ≤ time r s δ := le_self_add
  dsimp only
  rw [hw (time r s q) le_self_add,B_eq X r a γ hs h2,B_eq X r a γ hs h0,time_zero,
    hy _ (time_mono r s h1),hy _ hf,(time_mono r s).map_min,weight]
  ring

theorem regularized_backward_increment (h : SchemePath L c γ μ X u)
    (hs : 0 < s) (hδ : 0 < δ) (_hδ' : δ ≤ 1) (_hT : time r s δ ≤ 2)
    (hD : (δ:ℝ) < D) (hτ : IsStoppingTime (segment F r s)
      (fun ω => (τ ω : WithTop ℝ≥0))) (_hτ' : ∀ ω, τ ω ≤ δ)
    {Q : Measure Ω} (hQ : Q ≪ P) :
    Paths.PredictableField (segment F r s).predictable (field u r s a γ) ∧
    Paths.RepresentsLeft P (Y X r s a γ) (field u r s a γ) ∧
    Measurable[F r] (initial X r s a γ D) ∧
    (∀ ω, 1 ≤ initial X r s a γ D ω) ∧
    PredictableField (segment F r s) (test hs c γ D X u r τ) ∧
    ∃ J, pulled L r s δ (test hs c γ D X u r τ) J ∧
      (∀ᵐ ω ∂P, Reads X r s δ a γ D τ J ω) ∧
      ∀ᵐ ω ∂Q, Reads X r s δ a γ D τ J ω := by
  obtain ⟨ha,hg,hx⟩ := original_inputs h
  have hd : 0 < D := lt_trans (show 0 < (δ:ℝ) from hδ) hD
  have hm := initial_meas hx.adapted r hs a γ hd
  refine ⟨field_predictable hx.predictable r hs a γ,field_left hx r hs γ,hm,
    initial_ge _ _ _ _ _ _,test_pred hx.adapted hx.predictable hs c γ hd hτ,?_⟩
  obtain ⟨I,hI,he⟩ := physical h (time_lt_pole r hs hD) 0
  have hz : Measurable[F r] (weight X r s a γ D) := measurable_const.div hm
  have hb (ω) : |weight X r s a γ D ω| ≤ max 1 (scale s (k a γ)) := by
    have hi := initial_ge X r s a γ D ω
    have hn := (scale_pos hs (k a γ)).le
    rw [weight,abs_of_nonneg (div_nonneg hn (zero_le_one.trans hi))]
    exact (div_le_self hn hi).trans (le_max_right ..)
  obtain ⟨M,hM,hj⟩ := weighted_interval hI hz (le_max_left ..) hb
    (translate_stop hs hτ) (fun _ => le_self_add)
  have hh := transfer_reads X hs hD he hj
  refine ⟨fun q => M (time r s q),⟨M,?_,fun _ _ _ => rfl⟩,hh,hQ.ae_le hh⟩
  rw [restore_test ha hg hs hD]
  exact hM

/-- In particular this includes the actual mass bias at time two.
    No probability law or noise construction under the tilted measure is needed. -/
theorem mass_biased_backward_increment (h : SchemePath L c γ μ X u)
    (hs : 0 < s) (hδ : 0 < δ) (_hδ' : δ ≤ 1) (_hT : time r s δ ≤ 2)
    (hD : (δ:ℝ) < D) (hτ : IsStoppingTime (segment F r s)
      (fun ω => (τ ω : WithTop ℝ≥0))) (_hτ' : ∀ ω, τ ω ≤ δ)
    (ρ : Ω → ℝ≥0∞) :
    Paths.PredictableField (segment F r s).predictable (field u r s a γ) ∧
    Paths.RepresentsLeft P (Y X r s a γ) (field u r s a γ) ∧
    Measurable[F r] (initial X r s a γ D) ∧
    (∀ ω, 1 ≤ initial X r s a γ D ω) ∧
    PredictableField (segment F r s) (test hs c γ D X u r τ) ∧
    ∃ J, pulled L r s δ (test hs c γ D X u r τ) J ∧
      (∀ᵐ ω ∂P, Reads X r s δ a γ D τ J ω) ∧
      ∀ᵐ ω ∂P.withDensity ρ, Reads X r s δ a γ D τ J ω :=
  regularized_backward_increment h hs hδ _hδ' _hT hD hτ _hτ' (withDensity_absolutelyContinuous P ρ)

#check @mass_biased_backward_increment
#print axioms mass_biased_backward_increment
#check @weighted_interval
#print axioms weighted_interval
#check @transfer_reads
#print axioms transfer_reads
#check @regularized_backward_increment
#print axioms regularized_backward_increment
end Unified.Local16.Window05
end

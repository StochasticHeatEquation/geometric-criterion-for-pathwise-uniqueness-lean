import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

import Unified.HeatStart
import Unified.StopLimit
import Unified.RenewGrid
import Unified.BridgeLimitPath
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! The upper dyadic grid is a subsequence of Shift.up. Its last
point is exactly one when the original time is one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

def slot (n : ℕ) := 2^n - 1

def rounded (τ : Ω → ℝ≥0) (n : ℕ) := up τ (slot n)

theorem slot_limit : Tendsto slot atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  exact tendsto_atTop.2 fun k => (h.eventually (eventually_ge_atTop (k+1))).mono
    fun n hn => Nat.le_sub_one_of_lt hn

omit m in
theorem dyadic_range (bound : ∀ ω, τ ω ≤ 1) (n : ℕ) :
    (range (rounded τ n)).Finite ∧ ∀ ω, rounded τ n ω ≤ 1 := by
  let N := slot n + 1
  have pos : 0 < (N:ℝ≥0) := by exact_mod_cast Nat.succ_pos _
  have eq (ω) : rounded τ n ω = (⌈τ ω * (N:ℝ≥0)⌉₊ : ℝ≥0) / N := by
    simp only [N,Nat.cast_add,Nat.cast_one]; rfl
  have hi (ω) : ⌈τ ω * (N:ℝ≥0)⌉₊ ≤ N := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right (bound ω) (show 0 ≤ (N:ℝ≥0) from bot_le))
  constructor
  · refine ((finite_Iic N).image (fun k : ℕ => (k:ℝ≥0) / N)).subset ?_
    rintro _ ⟨ω,rfl⟩
    exact ⟨_,hi ω,(eq ω).symm⟩
  intro ω
  rw [eq,div_le_iff₀ pos,one_mul]
  exact Nat.cast_le.mpr (hi ω)

omit m in
theorem rounded_limit (τ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun n => rounded τ n ω) atTop (𝓝[≥] (τ ω)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(up_limit τ ω).comp slot_limit,
    Eventually.of_forall fun _ => up_lo τ _ ω⟩

theorem fiber (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hG : MeasurableSet[ht.measurableSpace] G) (n : ℕ) (r : ℝ≥0) :
    MeasurableSet[F r] (G ∩ {ω | rounded τ n ω = r}) := by
  have hs := up_stop ht (slot n)
  have le := ht.measurableSpace_mono hs (fun ω => WithTop.coe_le_coe.mpr (up_lo τ _ ω))
  have e := (hs.measurableSet_inter_eq_iff G r).mp ((le G hG).inter (hs.measurableSet_eq' r))
  simpa only [WithTop.coe_eq_coe,rounded] using e

theorem progressive (ha : Adapted F H) (hc : ∀ ω, IsCadlag (fun t => H t ω)) :
    IsStronglyProgressive F H := by
  intro t
  let : MeasurableSpace Ω := F t
  have hm (s : ℝ≥0) : Measurable (fun ω => H (min t s) ω) :=
    (ha _).mono (F.mono (min_le_left ..)) le_rfl
  have joint := BridgeLimit.joint_of_right (I := fun s ω => H (min t s) ω)
    hm (fun ω => (cadlag_min (hc ω) t).isRightContinuous)
  have h := joint.comp (show Measurable (fun p : Iic t × Ω => (p.1.val,p.2)) from
    (measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  convert h.stronglyMeasurable using 1
  funext p
  exact congrArg (fun s => H s p.2) (min_eq_right p.1.property).symm

theorem read_meas (ha : Adapted F H) (hc : ∀ ω, IsCadlag (fun t => H t ω))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable[ht.measurableSpace] (fun ω => H (τ ω) ω) :=
  measurable_stoppedValue (progressive ha hc) ht

theorem random_max_meas (ha : Adapted F H) (hc : ∀ ω, IsCadlag (fun t => H t ω))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable (fun ω => maximum (τ ω) 1 H ω) := by
  let N := fun t ω => H t ω - H (min (τ ω) t) ω
  have ad : Adapted F N := by
    intro t
    have hs : IsStoppingTime F (fun ω => ((min (τ ω) t : ℝ≥0) : WithTop ℝ≥0)) := by
      simpa only [WithTop.coe_min] using ht.min_const t
    exact (ha t).sub ((read_meas ha hc hs).mono
      (hs.measurableSpace_le_of_le_const (i := t) fun ω =>
        WithTop.coe_le_coe.mpr (min_le_right ..)) le_rfl)
  have eq : (fun ω => maximum (τ ω) 1 H ω) = peak (size N) 1 := by
    funext ω
    rw [← maximum_after H (τ ω) 1]
    have hz : ∀ t ≤ τ ω, N t ω = 0 := by
      intro t h
      simp [N,min_eq_right h]
    change maximum (τ ω) 1 N ω = _
    simp only [maximum,hz _ le_rfl,sub_zero,peak,size]
    apply le_antisymm
    · exact iSup₂_le fun s hs => le_iSup₂_of_le _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl
    refine iSup₂_le fun s hs => ?_
    rcases le_total s (τ ω) with h|h
    · simp [hz s h]
    exact le_iSup₂_of_le (s:ℝ) ⟨h,hs⟩ (by simp)
  rw [eq]
  exact peak_meas_cadlag ad (fun ω => (hc ω).sub (cadlag_min (hc ω) (τ ω))) 1

end Unified.Local18.Backward

end


/-! All suprema are Foundation's pointwise ENNReal suprema. The
conversion to real conditional expectations loses no mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

def inc (H : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :=
  (maximum (τ ω) 1 H ω).toReal

def cost (H : ℝ≥0 → Ω → ℝ) (γ C : ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :=
  C * (1 + H (τ ω) ω ^ γ)

structure Data (F : Filtration ℝ≥0 m) (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) (q : ℝ) : Prop where
  adapted : Adapted F H
  cadlag : ∀ ω, IsCadlag (fun t => H t ω)
  positive : ∀ t ≤ 1, ∀ ω, 0 ≤ H t ω
  exponent : 1 < q
  moment : (∫⁻ ω, peak (size H) 1 ω ^ q ∂P) < ∞

omit m in
theorem max_one (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : maximum 1 1 H ω = 0 := by
  simp [maximum]

omit m in
theorem max_le (H : ℝ≥0 → Ω → ℝ) {r : ℝ≥0} (hr : r ≤ 1) (ω : Ω) :
    maximum r 1 H ω ≤ 2 * peak (size H) 1 ω := by
  rw [two_mul]
  refine iSup₂_le fun s hs => ?_
  exact (eNorm_sub_le ..).trans (add_le_add
    (le_iSup₂_of_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl)
    (le_iSup₂_of_le r hr le_rfl))

variable (h : Data F P H q)
include h

theorem peak_fin (ω : Ω) : peak (size H) 1 ω ≠ ∞ := by
  obtain ⟨b,hb⟩ := (isBounded_image_of_isCadlag_of_isCompact (h.cadlag ω)
    (isCompact_Icc (a := 0) (b := 1))).bddAbove
  suffices peak (size H) 1 ω ≤ ENNReal.ofReal b from (this.trans_lt ENNReal.ofReal_lt_top).ne
  refine iSup₂_le fun t ht => ?_
  rw [size,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (h.positive _ ht ω)]
  exact ENNReal.ofReal_le_ofReal (hb ⟨t,⟨bot_le,ht⟩,rfl⟩)

theorem max_fin {r : ℝ≥0} (hr : r ≤ 1) (ω : Ω) : maximum r 1 H ω ≠ ∞ :=
  ((max_le H hr ω).trans_lt (ENNReal.mul_lt_top (by norm_num) (peak_fin h ω).lt_top)).ne

theorem peak_read {r : ℝ≥0} (hr : r ≤ 1) (ω : Ω) :
    H r ω ≤ (peak (size H) 1 ω).toReal := by
  have e : ‖H r ω‖ₑ ≤ peak (size H) 1 ω := le_iSup₂_of_le r hr le_rfl
  simpa only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (h.positive _ hr ω),
    ENNReal.toReal_ofReal (h.positive _ hr ω)] using ENNReal.toReal_mono (peak_fin h ω) e

variable [IsProbabilityMeasure P]

theorem peak_int : Integrable (fun ω => (peak (size H) 1 ω).toReal) P := by
  apply integrable_toReal_of_lintegral_ne_top (peak_meas_cadlag h.adapted h.cadlag _).aemeasurable
  have e : (∫⁻ ω, 1 + peak (size H) 1 ω ^ q ∂P) < ∞ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨by simp,h.moment⟩
  refine ((lintegral_mono ?_).trans_lt e).ne
  intro ω
  rcases le_total (peak (size H) 1 ω) 1 with lo|hi
  · exact lo.trans le_self_add
  exact le_trans (b := peak (size H) 1 ω ^ q) (by
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hi h.exponent.le) le_add_self

theorem inc_int (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    Integrable (inc H τ) P := by
  refine ((peak_int h).const_mul 2).mono'
    (random_max_meas h.adapted h.cadlag ht).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [inc,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (peak_fin h ω)) (max_le H (b ω) ω)

omit [IsProbabilityMeasure P] in
theorem cost_meas (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (γ C : ℝ) :
    Measurable[ht.measurableSpace] (cost H γ C τ) := by
  have mread := read_meas h.adapted h.cadlag ht
  let : MeasurableSpace Ω := ht.measurableSpace
  exact measurable_const.mul (measurable_const.add (mread.pow_const γ))

omit [IsProbabilityMeasure P] in
theorem cost_dom (hg : γ ∈ Ioo (0:ℝ) 1) (C : ℝ) (b : ∀ ω, τ ω ≤ 1) (ω : Ω) :
    ‖cost H γ C τ ω‖ ≤ ‖C‖ * (2 + (peak (size H) 1 ω).toReal) := by
  have hp := h.positive _ (b ω) ω
  rw [cost,norm_mul,Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hp _))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have ht := peak_read h (b ω) ω
  rcases le_total (H (τ ω) ω) 1 with lo|hi
  · linarith [Real.rpow_le_one hp lo hg.1.le]
  linarith [Real.rpow_le_self_of_one_le hi hg.2.le]

theorem cost_int (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1)
    (hg : γ ∈ Ioo (0:ℝ) 1) (C : ℝ) : Integrable (cost H γ C τ) P :=
  (((integrable_const 2).add (peak_int h)).const_mul ‖C‖).mono'
    ((cost_meas h ht γ C).mono ht.measurableSpace_le le_rfl).aestronglyMeasurable
    (ae_of_all _ (cost_dom h hg C b))

end Unified.Local18.Backward

end


/-! Transfer the deterministic estimate on each fiber of the dyadic
stopping time. All events are tested in the original filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

def AtTimes (P : Measure Ω) (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ) (γ C : ℝ) : Prop :=
  ∀ r : ℝ≥0, r < 1 → P[inc H (fun _ => r) | F r] ≤ᵐ[P] cost H γ C (fun _ => r)

variable [IsProbabilityMeasure P]

theorem constant_nonneg (d : AtTimes P F H γ C) (pos : ∀ ω, 0 ≤ H 0 ω) : 0 ≤ C := by
  have h : 0 ≤ᵐ[P] inc H (fun _ => 0) := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  obtain ⟨ω,hw⟩ := ((condExp_nonneg (m := F 0) h).trans (d 0 zero_lt_one)).exists
  exact nonneg_of_mul_nonneg_left (show 0 ≤ C * (1 + H 0 ω ^ γ) from hw)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (pos ω) _))

theorem cond_of_events {a : MeasurableSpace Ω} (ha : a ≤ m) {f g : Ω → ℝ}
    (i : Integrable f P) (j : Integrable g P) (mg : Measurable[a] g)
    (ev : ∀ G, MeasurableSet[a] G → (∫ ω in G, f ω ∂P) ≤ ∫ ω in G, g ω ∂P) :
    P[f | a] ≤ᵐ[P] g := by
  apply ae_of_ae_trim ha
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim ha stronglyMeasurable_condExp)
    (j.trim ha mg.stronglyMeasurable) ?_
  intro G hG _
  rw [← setIntegral_trim ha stronglyMeasurable_condExp hG,
    ← setIntegral_trim ha mg.stronglyMeasurable hG,setIntegral_condExp ha i hG]
  exact ev G hG

variable (h : Data F P H q) (hg : γ ∈ Ioo (0:ℝ) 1) (d : AtTimes P F H γ C)
include h hg d

theorem deterministic_event {r : ℝ≥0} (hr : r ≤ 1) (hG : MeasurableSet[F r] G) :
    (∫⁻ ω in G, maximum r 1 H ω ∂P) ≤
      ∫⁻ ω in G, ENNReal.ofReal (cost H γ C (fun _ => r) ω) ∂P := by
  rcases hr.eq_or_lt with rfl|lt
  · simp only [max_one,lintegral_zero,zero_le]
  have hs := isStoppingTime_const F r
  have i := inc_int h (τ := fun _ => r) hs (fun _ => lt.le)
  have j := cost_int h (τ := fun _ => r) hs (fun _ => lt.le) hg C
  have ci := constant_nonneg d (h.positive _ zero_le_one)
  have pj : ∀ ω, 0 ≤ cost H γ C (fun _ => r) ω := fun ω =>
    mul_nonneg ci (add_nonneg zero_le_one (Real.rpow_nonneg (h.positive r lt.le ω) _))
  have le : (∫ ω in G, inc H (fun _ => r) ω ∂P) ≤ ∫ ω in G, cost H γ C (fun _ => r) ω ∂P := by
    rw [← setIntegral_condExp (F.le r) i hG]
    exact setIntegral_mono_ae integrable_condExp.integrableOn j.integrableOn (d r lt)
  have e := ENNReal.ofReal_le_ofReal le
  rw [ofReal_integral_eq_lintegral_ofReal i.integrableOn
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal j.integrableOn (ae_of_all _ pj)] at e
  simpa only [inc,ENNReal.ofReal_toReal (max_fin h lt.le _)] using e

theorem rounded_event (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (b : ∀ ω, τ ω ≤ 1) (hG : MeasurableSet[ht.measurableSpace] G) (n : ℕ) :
    (∫⁻ ω in G, maximum (rounded τ n ω) 1 H ω ∂P) ≤
      ∫⁻ ω in G, ENNReal.ofReal (cost H γ C (rounded τ n) ω) ∂P := by
  obtain ⟨fin,bn⟩ := dyadic_range b n
  have eq := fiber ht hG n
  change _ ≤ ∫⁻ ω in G, ENNReal.ofReal (cost H γ C (fun _ => rounded τ n ω) ω) ∂P
  rw [partition_integral fin.countable eq (fun r => maximum r 1 H),
    partition_integral fin.countable eq (fun r ω => ENNReal.ofReal (cost H γ C (fun _ => r) ω))]
  apply tsum_le_tsum
  rintro ⟨r,ω,rfl⟩
  exact deterministic_event h hg d (bn ω) (eq _)

end Unified.Local18.Backward

end


/-! Eventwise Fatou on the left and dominated convergence on the
right. The cost is not assumed to decrease in time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] (h : Data F P H q) (hg : γ ∈ Ioo (0:ℝ) 1)
    (d : AtTimes P F H γ C)
include h hg

theorem cost_limit (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (b : ∀ ω, τ ω ≤ 1) (G : Set Ω) (C : ℝ) :
    Tendsto (fun n => ∫ ω in G, cost H γ C (rounded τ n) ω ∂P) atTop
      (𝓝 (∫ ω in G, cost H γ C τ ω ∂P)) := by
  have stop (n : ℕ) : IsStoppingTime F (fun ω => (rounded τ n ω : WithTop ℝ≥0)) :=
    up_stop ht (slot n)
  have bound : Integrable (fun ω => ‖C‖ * (2 + (peak (size H) 1 ω).toReal)) P :=
    ((integrable_const 2).add (peak_int h)).const_mul ‖C‖
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((cost_meas h (stop n) γ C).mono (stop n).measurableSpace_le le_rfl).aestronglyMeasurable)
    bound.integrableOn (fun n => ae_of_all _ (cost_dom h hg C (dyadic_range b n).2)) ?_
  filter_upwards with ω
  have he := (continuousWithinAt_Ioi_iff_Ici.mp
    ((h.cadlag ω).isRightContinuous (τ ω))).tendsto.comp (rounded_limit τ ω)
  exact tendsto_const_nhds.mul (tendsto_const_nhds.add
    (he.rpow_const (Or.inr hg.1.le)))

include d

theorem event_limit (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (b : ∀ ω, τ ω ≤ 1) (hG : MeasurableSet[ht.measurableSpace] G) :
    (∫ ω in G, inc H τ ω ∂P) ≤ ∫ ω in G, cost H γ C τ ω ∂P := by
  have stop (n : ℕ) : IsStoppingTime F (fun ω => (rounded τ n ω : WithTop ℝ≥0)) :=
    up_stop ht (slot n)
  have ci := constant_nonneg d (h.positive _ zero_le_one)
  have pos {σ : Ω → ℝ≥0} (e : ∀ ω, σ ω ≤ 1) (ω : Ω) : 0 ≤ cost H γ C σ ω :=
    mul_nonneg ci (add_nonneg zero_le_one (Real.rpow_nonneg (h.positive _ (e ω) ω) _))
  have l := ENNReal.tendsto_ofReal (cost_limit h hg ht b G C)
  have right (n : ℕ) : (∫⁻ ω in G, maximum (rounded τ n ω) 1 H ω ∂P) ≤
      ENNReal.ofReal (∫ ω in G, cost H γ C (rounded τ n) ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (cost_int h (stop n) (dyadic_range b n).2 hg C).integrableOn
      (ae_of_all _ (pos (dyadic_range b n).2))]
    exact rounded_event h hg d ht b hG n
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (pos b))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (inc_int h ht b).integrableOn
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  refine le_trans ?_ ((lintegral_liminf_le (μ := P.restrict G) (u := atTop)
    (f := fun n ω => maximum (rounded τ n ω) 1 H ω)
    (fun n => random_max_meas h.adapted h.cadlag (stop n))).trans
    ((liminf_le_liminf (Eventually.of_forall right)).trans_eq l.liminf_eq))
  apply lintegral_mono
  intro ω
  exact (ENNReal.ofReal_toReal (max_fin h (b ω) ω)).le.trans
    (maximum_le_liminf h.cadlag 1 ω (d := fun n => rounded τ n ω)
      (fun n => up_lo τ (slot n) ω) (tendsto_nhdsWithin_iff.mp (rounded_limit τ ω)).1)

theorem stopping_backward_tail (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (b : ∀ ω, τ ω ≤ 1) :
    P[inc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ C τ :=
  cond_of_events ht.measurableSpace_le (inc_int h ht b) (cost_int h ht b hg C)
    (cost_meas h ht γ C) (fun _ => event_limit h hg d ht b)

end Unified.Local18.Backward

end
/-! Conversion of a deterministic q-th conditional estimate to first
moments before any stopping argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] (h : Data F P H q)

theorem root_bound {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ L) (hq : 1 < q)
    (e : x^q ≤ L * (1 + y^(q*γ))) : x ≤ L^(1/q) * (1 + y^γ) := by
  have hp := zero_lt_one.trans hq
  apply (Real.rpow_le_rpow_iff hx (by positivity) hp).mp
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hl,
    one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  refine e.trans (mul_le_mul_of_nonneg_left ?_ hl)
  have ee := Real.add_rpow_le_rpow_add zero_le_one (Real.rpow_nonneg hy γ) hq.le
  rwa [Real.one_rpow,← Real.rpow_mul hy,mul_comm γ q] at ee

include h

omit [IsProbabilityMeasure P] in
theorem inc_power_int {r : ℝ≥0} (hr : r ≤ 1) :
    Integrable (fun ω => inc H (fun _ => r) ω ^ q) P := by
  have hp := (zero_lt_one.trans h.exponent).le
  have fm := (maximum_meas h.adapted h.cadlag r 1).pow_const q
  have fin : (∫⁻ ω, maximum r 1 H ω ^ q ∂P) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.rpow_le_rpow (max_le H hr ω) hp) ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp (by norm_num)).ne]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (by norm_num)) h.moment
  simp only [inc,ENNReal.toReal_rpow]
  exact integrable_toReal_of_lintegral_ne_top fm.aemeasurable fin.ne

theorem first_by_jensen {L : ℝ} (hl : 0 ≤ L)
    (bound : ∀ r : ℝ≥0, r < 1 →
      P[fun ω => inc H (fun _ => r) ω ^ q | F r] ≤ᵐ[P] fun ω => L * (1 + H r ω^(q*γ))) :
    AtTimes P F H γ (L^(1/q)) := by
  intro r hr
  have i := inc_int h (τ := fun _ => r) (isStoppingTime_const F r) (fun _ => hr.le)
  have pp : 0 ≤ᵐ[P] inc H (fun _ => r) := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have cont : Continuous (fun x : ℝ => x ^ q) :=
    Real.continuous_rpow_const (zero_lt_one.trans h.exponent).le
  have e := (convexOn_rpow h.exponent.le).map_condExp_le (F.le r)
    cont.continuousOn.lowerSemicontinuousOn pp isClosed_Ici i (inc_power_int h hr.le)
  filter_upwards [e,bound r hr,condExp_nonneg (m := F r) pp] with ω he hb hp
  exact root_bound hp (h.positive _ hr.le ω) hl h.exponent (he.trans hb)

theorem first_by_condLExp {K : ℝ≥0∞} (hk : K ≠ ∞) (hg : 0 < γ)
    (bound : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖H r ω‖ₑ^(q*γ))) :
    AtTimes P F H γ (K.toReal^(1/q)) := by
  apply first_by_jensen h ENNReal.toReal_nonneg
  intro r hr
  have hp := (zero_lt_one.trans h.exponent).le
  have ep := condLExp_ofReal (F r) (inc_power_int h hr.le) (ae_of_all _ fun ω =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have cv (ω : Ω) : ENNReal.ofReal (inc H (fun _ => r) ω ^ q) = maximum r 1 H ω ^ q := by
    rw [inc,ENNReal.toReal_rpow,ENNReal.ofReal_toReal
      (ENNReal.rpow_lt_top_of_nonneg hp (max_fin h hr.le ω)).ne]
  simp_rw [cv] at ep
  filter_upwards [ep,bound r hr] with ω he hb
  have p := h.positive r hr.le ω
  have g := mul_nonneg hp hg.le
  rw [he,Real.eNorm_of_nonneg p,ENNReal.ofReal_rpow_of_nonneg p g,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg p _),
    ← ENNReal.ofReal_toReal hk,← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

theorem stopping_from_q {K : ℝ≥0∞} (hk : K ≠ ∞) (hg : γ ∈ Ioo (0:ℝ) 1)
    (bound : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖H r ω‖ₑ^(q*γ)))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[inc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ (K.toReal^(1/q)) τ :=
  stopping_backward_tail h hg (first_by_condLExp h hk hg.1 bound) ht b

end Unified.Local18.Backward

end


/-! The initial reading and deterministic conditional bound suffice for
the maximal moment used in the stopping argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] {K : ℝ≥0∞}

theorem moment_from_origin {a : ℝ} (hi : H 0 =ᵐ[P] fun _ => a) (hq : 1 < q)
    (hg : 0 < γ) (hk : K ≠ ∞)
    (e : P⁻[fun ω => maximum 0 1 H ω ^ q | F 0] ≤ᵐ[P]
      fun ω => K * (1 + ‖H 0 ω‖ₑ^(q*γ))) :
    (∫⁻ ω, peak (size H) 1 ω ^ q ∂P) < ∞ := by
  have p := zero_lt_one.trans hq
  have w : (∫⁻ ω, maximum 0 1 H ω ^ q ∂P) < ∞ := by
    rw [← lintegral_condLExp (F.le 0) P (fun ω => maximum 0 1 H ω ^ q)]
    refine lt_of_le_of_lt (lintegral_mono_ae
      (g := fun _ => K * (1 + ‖a‖ₑ^(q*γ))) ?_) ?_
    · filter_upwards [hi,e] with ω hw he
      simpa only [hw] using he
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_lt_top hk.lt_top (ENNReal.add_lt_top.mpr ⟨by simp,
      ENNReal.rpow_lt_top_of_nonneg (mul_pos p hg).le (by finiteness)⟩)
  have b (ω : Ω) : peak (size H) 1 ω ≤ ‖H 0 ω‖ₑ + maximum 0 1 H ω := by
    refine iSup₂_le fun s hs => ?_
    have ht : ‖H s ω - H 0 ω‖ₑ ≤ maximum 0 1 H ω :=
      le_iSup₂_of_le (s:ℝ) ⟨by simp,NNReal.coe_le_coe.mpr hs⟩ (by simp)
    change ‖H s ω‖ₑ ≤ _
    simpa only [show H 0 ω + (H s ω - H 0 ω) = H s ω by abel] using (eNorm_add_le (H 0 ω) (H s ω - H 0 ω)).trans
      (add_le_add le_rfl ht)
  refine lt_of_le_of_lt (lintegral_mono_ae
    (g := fun ω => (2:ℝ≥0∞)^q * (‖a‖ₑ^q + maximum 0 1 H ω ^ q)) ?_) ?_
  · filter_upwards [hi] with ω hw
    simpa only [hw] using (ENNReal.rpow_le_rpow (b ω) p.le).trans
      (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ p.le)
  have tf := ENNReal.rpow_lt_top_of_nonneg p.le (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  rw [lintegral_const_mul' _ _ tf.ne,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one]
  exact ENNReal.mul_lt_top tf (ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg p.le (by finiteness),w⟩)

theorem heat_projection_tail {μ : FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {x : ℝ}
    (init : Y 0 =ᵐ[P] fun _ => μ)
    (trace : ∀ r : ℝ≥0, r < 1 → H r =ᵐ[P] fun ω => HeatStart.evolve (Y r ω) (1-r) x)
    (ha : Adapted F H) (hc : ∀ ω, IsCadlag (fun s => H s ω))
    (pos : ∀ r ≤ 1, ∀ ω, 0 ≤ H r ω)
    (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1) (hk : K ≠ ∞)
    (bound : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖H r ω‖ₑ^(q*γ)))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[inc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ (K.toReal^(1/q)) τ := by
  have hi : H 0 =ᵐ[P] fun _ => HeatStart.evolve μ 1 x := by
    filter_upwards [init,trace 0 zero_lt_one] with ω hw he
    simpa only [hw,NNReal.coe_zero,sub_zero] using he
  have moment := moment_from_origin (F := F) hi hq hg.1 hk (bound 0 zero_lt_one)
  exact stopping_from_q ⟨ha,hc,pos,hq,moment⟩ hk hg bound ht b

end Unified.Local18.Backward

end


/-! Statement on the closed unit interval. Neither adaptation nor
regularity is requested of the extension beyond one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

def osc (H : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (ω : Ω) :=
  ⨆ u : Icc (τ ω) 1, |H u.val ω - H (τ ω) ω|

omit m in
theorem inc_eq (H : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) : inc H τ = osc H τ := by
  funext ω
  have he : maximum (τ ω) 1 H ω =
      ⨆ u : Icc (τ ω) 1, ‖H u.val ω - H (τ ω) ω‖ₑ := by
    apply le_antisymm
    · apply iSup₂_le
      intro s hs
      have h₁ : τ ω ≤ s.toNNReal := by
        simpa using Real.toNNReal_mono hs.1
      exact le_iSup_of_le (⟨_,h₁,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩ : Icc (τ ω) 1) le_rfl
    apply iSup_le
    intro u
    exact le_iSup₂_of_le (u.val:ℝ)
      ⟨NNReal.coe_le_coe.mpr u.property.1,NNReal.coe_le_coe.mpr u.property.2⟩ (by simp)
  unfold inc osc
  rw [he,ENNReal.toReal_iSup (fun _ => by finiteness)]
  simp only [Real.eNorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _)]

omit m in
theorem capped_osc (H : ℝ≥0 → Ω → ℝ) (b : ∀ ω, τ ω ≤ 1) :
    inc (fun t => H (min 1 t)) τ = osc H τ := by
  rw [inc_eq]
  funext ω
  apply iSup_congr
  intro u
  simp only [min_eq_right u.property.2,min_eq_right (b ω)]

theorem unit_stopping_tail [IsProbabilityMeasure P]
    (ad : ∀ t ≤ 1, Measurable[F t] (H t))
    (hc : ∀ ω, IsCadlag (fun t => H (min 1 t) ω))
    (pos : ∀ r ≤ 1, ∀ ω, 0 ≤ H r ω)
    (hq : 1 < q) (moment : (∫⁻ ω, peak (size H) 1 ω ^ q ∂P) < ∞)
    (hg : γ ∈ Ioo (0:ℝ) 1)
    (d : ∀ r : ℝ≥0, r < 1 → P[osc H (fun _ => r) | F r] ≤ᵐ[P]
      fun ω => C * (1 + H r ω ^ γ))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[osc H τ | ht.measurableSpace] ≤ᵐ[P] fun ω => C * (1 + H (τ ω) ω ^ γ) := by
  let X := fun t => H (min 1 t)
  have e : peak (size X) 1 = peak (size H) 1 := by
    funext ω
    refine iSup_congr fun t => iSup_congr fun he => ?_
    simp only [size,X,min_eq_right he]
  have h : Data F P X q := by
    refine ⟨fun t => (ad _ (min_le_left 1 t)).mono (F.mono (min_le_right ..)) le_rfl,
      hc,fun t _ => pos _ (min_le_left 1 t),hq,?_⟩
    rwa [e]
  have det : AtTimes P F X γ C := by
    intro r hr
    rw [show inc X (fun _ => r) = _ from capped_osc H (τ := fun _ => r) (fun _ => hr.le)]
    filter_upwards [d r hr] with ω hw
    simpa only [cost,X,min_eq_right hr.le] using hw
  have he := stopping_backward_tail h hg det ht b
  rw [show inc X τ = _ from capped_osc H b] at he
  filter_upwards [he] with ω hw
  simpa only [cost,X,min_eq_right (b ω)] using hw

end Unified.Local18.Backward
end

/-! One null set for regularity on a complete filtration. Conditional
estimates still use separate null sets for separate deterministic times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem regular_version (ha : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted F X ∧ (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (∀ s ≤ 1, ∀ ω, 0 ≤ X s ω) ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = H t ω := by
  classical
  let G := {ω | IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω}
  have mg (t) : MeasurableSet[F t] G := (Filtration.IsComplete.measurableSet_of_null
    (μ := P) (show P Gᶜ = 0 from mem_ae_iff.mp hc) t).of_compl
  refine ⟨fun t => G.indicator (H t),fun t => (ha t).indicator (mg t),?_,?_,?_⟩
  · intro ω
    by_cases hw : ω ∈ G
    · simp only [indicator_of_mem hw]
      exact hw.1
    simp only [indicator_of_notMem hw]
    exact IsCadlag.const
  · intro s hs ω
    by_cases hw : ω ∈ G
    · simpa only [indicator_of_mem hw] using hw.2 s hs
    simp only [indicator_of_notMem hw,le_refl]
  filter_upwards [hc] with ω hw t
  exact indicator_of_mem (show ω ∈ G from hw) _

omit m in
theorem max_congr {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (eq : ∀ t, X t ω = H t ω) (r : ℝ≥0) :
    maximum r 1 X ω = maximum r 1 H ω := by
  simp only [maximum,eq]

theorem stopping_ae (ha : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω)
    (hq : 1 < q) (moment : (∫⁻ ω, peak (size H) 1 ω ^ q ∂P) < ∞)
    (hg : γ ∈ Ioo (0:ℝ) 1) (d : AtTimes P F H γ C)
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[inc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ C τ := by
  obtain ⟨X,hx,cx,px,eq⟩ := regular_version ha hc
  have e (σ : Ω → ℝ≥0) : inc X σ =ᵐ[P] inc H σ :=
    eq.mono fun ω hw => congrArg ENNReal.toReal (max_congr hw (σ ω))
  have h : Data F P X q := by
    refine ⟨hx,cx,px,hq,lt_of_eq_of_lt (lintegral_congr_ae ?_) moment⟩
    filter_upwards [eq] with ω hw
    simp only [peak,size,hw]
  have det : AtTimes P F X γ C := by
    intro r hr
    filter_upwards [condExp_congr_ae (m := F r) (e (fun _ => r)),d r hr,eq] with ω he hd hw
    rw [he]
    simpa only [cost,hw] using hd
  filter_upwards [condExp_congr_ae (m := ht.measurableSpace) (e τ),
    stopping_backward_tail h hg det ht b,eq] with ω he hd hw
  rw [← he]
  simpa only [cost,hw] using hd

theorem trace_stopping {a : ℝ} {K : ℝ≥0∞} (ha : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω)
    (hi : H 0 =ᵐ[P] fun _ => a) (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1) (hk : K ≠ ∞)
    (bound : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖H r ω‖ₑ^(q*γ)))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[osc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ (K.toReal^(1/q)) τ := by
  obtain ⟨X,hx,cx,px,eq⟩ := regular_version ha hc
  have hb : ∀ r : ℝ≥0, r < 1 →
      P⁻[fun ω => maximum r 1 X ω ^ q | F r] ≤ᵐ[P] fun ω => K * (1 + ‖X r ω‖ₑ^(q*γ)) := by
    intro r hr
    have e : (fun ω => maximum r 1 X ω ^ q) =ᵐ[P] fun ω => maximum r 1 H ω ^ q :=
      eq.mono fun ω hw => congrArg (fun z : ℝ≥0∞ => z ^ q) (max_congr hw r)
    have ce : P⁻[fun ω => maximum r 1 X ω ^ q | F r] =ᵐ[P]
        P⁻[fun ω => maximum r 1 H ω ^ q | F r] := condLExp_congr_ae e
    filter_upwards [ce,bound r hr,eq] with ω he hd hw
    rw [he,hw]
    exact hd
  have ix : X 0 =ᵐ[P] fun _ => a := by
    filter_upwards [eq,hi] with ω hw he
    exact (hw 0).trans he
  have h : Data F P X q := ⟨hx,cx,px,hq,
    moment_from_origin (F := F) ix hq hg.1 hk (hb 0 zero_lt_one)⟩
  have ec : inc X τ =ᵐ[P] inc H τ :=
    eq.mono fun ω hw => congrArg ENNReal.toReal (max_congr hw (τ ω))
  rw [← inc_eq]
  filter_upwards [condExp_congr_ae (m := ht.measurableSpace) ec,
    stopping_from_q h hk hg hb ht b,eq] with ω he hd hw
  rw [← he]
  simpa only [cost,hw] using hd

theorem clock_to_stopping {a α : ℝ} {K L : ℝ≥0∞} {A : ℝ≥0 → Ω → ℝ≥0∞}
    (ha : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω) ∧ ∀ s ≤ 1, 0 ≤ H s ω)
    (hi : H 0 =ᵐ[P] fun _ => a) (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1)
    (hk : K ≠ ∞) (hl : L ≠ ∞)
    (p : ∀ r : ℝ≥0, r < 1 → P⁻[fun ω => maximum r 1 H ω ^ q | F r] ≤ᵐ[P]
      fun ω => K * P⁻[fun w => A r w ^ (q/α) | F r] ω)
    (c : ∀ r : ℝ≥0, r < 1 → P⁻[fun w => A r w ^ (q/α) | F r] ≤ᵐ[P]
      fun ω => L * (1 + ‖H r ω‖ₑ^(q*γ)))
    (ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (b : ∀ ω, τ ω ≤ 1) :
    P[osc H τ | ht.measurableSpace] ≤ᵐ[P] cost H γ ((K*L).toReal^(1/q)) τ := by
  refine trace_stopping ha hc hi hq hg (ENNReal.mul_ne_top hk hl) ?_ ht b
  intro r hr
  filter_upwards [p r hr,c r hr] with ω hp he
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_right he _)

end Unified.Local18.Backward
end

/-! Signature of the deterministic output in Local17.Backward.close.
The equality to the heat reading is only invoked at deterministic r.
No passage to a common null set over r is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Tail Unified.Shift
open scoped NNReal ENNReal
namespace Unified.Local18.Backward
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {q γ C : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem bridge_descent {μ : FiniteMeasure ℝ} {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {x α : ℝ} {M : ℝ≥0 → Ω → ℝ} {B : ℝ → ℝ≥0∞}
    (ha : 1 < α) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (hf : ∀ q : ℝ, 1 < q → q < α → B q ≠ ∞)
    (ad : Adapted F M) (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (hz : ∀ᵐ ω ∂P, M 0 ω = 0)
    (trace : ∀ r : ℝ≥0, r < 1 →
      (fun ω => HeatStart.evolve (Y r ω) ((1:ℝ≥0)-r : ℝ) x) =ᵐ[P]
        fun ω => HeatStart.evolve μ 1 x + M r ω)
    (pos : ∀ᵐ ω ∂P, ∀ t ≤ 1, 0 ≤ HeatStart.evolve μ 1 x + M t ω)
    (bound : ∀ r : ℝ≥0, r < 1 → ∀ q : ℝ, 1 ≤ q → q < α →
      P⁻[fun ω => maximum r 1 (fun t w => HeatStart.evolve μ 1 x + M t w) ω ^ q | F r]
        ≤ᵐ[P] fun ω => B q * (1 +
          ENNReal.ofReal (HeatStart.evolve (Y r ω) ((1:ℝ≥0)-r : ℝ) x) ^ (q*γ))) :
    let V := fun t ω => HeatStart.evolve μ 1 x + M t ω
    ∃ q : ℝ, 1 < q ∧ q < α ∧ ∀ τ : Ω → ℝ≥0,
      ∀ ht : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)), (∀ ω, τ ω ≤ 1) →
      P[osc V τ | ht.measurableSpace] ≤ᵐ[P] cost V γ ((B q).toReal^(1/q)) τ := by
  intro V
  obtain ⟨q,hq,hlt⟩ := exists_between ha
  have hv : Adapted F V := fun t => measurable_const.add (ad t)
  have cv : ∀ᵐ ω ∂P, IsCadlag (fun t => V t ω) ∧ ∀ t ≤ 1, 0 ≤ V t ω :=
    pos.mono fun ω hw => ⟨IsCadlag.const.add (hc ω),hw⟩
  have hi : V 0 =ᵐ[P] fun _ => HeatStart.evolve μ 1 x := by
    filter_upwards [hz] with ω hw
    simp only [V,hw,add_zero]
  have g : γ ∈ Ioo (0:ℝ) 1 :=
    ⟨(div_pos zero_lt_one (zero_lt_one.trans ha)).trans_le hg,hg'⟩
  refine ⟨q,hq,hlt,fun τ ht b => trace_stopping hv cv hi hq g (hf q hq hlt) ?_ ht b⟩
  intro r hr
  filter_upwards [trace r hr,bound r hr q hq.le hlt,pos] with ω he hb hp
  rw [Real.eNorm_of_nonneg (show 0 ≤ V r ω from hp r hr.le)]
  rw [he] at hb
  exact hb

end Unified.Local18.Backward

/-! Local declaration checks. -/
#check Unified.Local18.Backward.slot
#print axioms Unified.Local18.Backward.slot
#check Unified.Local18.Backward.rounded
#print axioms Unified.Local18.Backward.rounded
#check Unified.Local18.Backward.slot_limit
#print axioms Unified.Local18.Backward.slot_limit
#check Unified.Local18.Backward.dyadic_range
#print axioms Unified.Local18.Backward.dyadic_range
#check Unified.Local18.Backward.rounded_limit
#print axioms Unified.Local18.Backward.rounded_limit
#check Unified.Local18.Backward.fiber
#print axioms Unified.Local18.Backward.fiber
#check Unified.Local18.Backward.progressive
#print axioms Unified.Local18.Backward.progressive
#check Unified.Local18.Backward.read_meas
#print axioms Unified.Local18.Backward.read_meas
#check Unified.Local18.Backward.random_max_meas
#print axioms Unified.Local18.Backward.random_max_meas
#check Unified.Local18.Backward.inc
#print axioms Unified.Local18.Backward.inc
#check Unified.Local18.Backward.cost
#print axioms Unified.Local18.Backward.cost
#check Unified.Local18.Backward.Data
#print axioms Unified.Local18.Backward.Data
#check Unified.Local18.Backward.max_one
#print axioms Unified.Local18.Backward.max_one
#check Unified.Local18.Backward.max_le
#print axioms Unified.Local18.Backward.max_le
#check Unified.Local18.Backward.peak_fin
#print axioms Unified.Local18.Backward.peak_fin
#check Unified.Local18.Backward.max_fin
#print axioms Unified.Local18.Backward.max_fin
#check Unified.Local18.Backward.peak_read
#print axioms Unified.Local18.Backward.peak_read
#check Unified.Local18.Backward.peak_int
#print axioms Unified.Local18.Backward.peak_int
#check Unified.Local18.Backward.inc_int
#print axioms Unified.Local18.Backward.inc_int
#check Unified.Local18.Backward.cost_meas
#print axioms Unified.Local18.Backward.cost_meas
#check Unified.Local18.Backward.cost_dom
#print axioms Unified.Local18.Backward.cost_dom
#check Unified.Local18.Backward.cost_int
#print axioms Unified.Local18.Backward.cost_int
#check Unified.Local18.Backward.AtTimes
#print axioms Unified.Local18.Backward.AtTimes
#check Unified.Local18.Backward.constant_nonneg
#print axioms Unified.Local18.Backward.constant_nonneg
#check Unified.Local18.Backward.cond_of_events
#print axioms Unified.Local18.Backward.cond_of_events
#check Unified.Local18.Backward.deterministic_event
#print axioms Unified.Local18.Backward.deterministic_event
#check Unified.Local18.Backward.rounded_event
#print axioms Unified.Local18.Backward.rounded_event
#check Unified.Local18.Backward.cost_limit
#print axioms Unified.Local18.Backward.cost_limit
#check Unified.Local18.Backward.event_limit
#print axioms Unified.Local18.Backward.event_limit
#check Unified.Local18.Backward.stopping_backward_tail
#print axioms Unified.Local18.Backward.stopping_backward_tail
#check Unified.Local18.Backward.root_bound
#print axioms Unified.Local18.Backward.root_bound
#check Unified.Local18.Backward.inc_power_int
#print axioms Unified.Local18.Backward.inc_power_int
#check Unified.Local18.Backward.first_by_jensen
#print axioms Unified.Local18.Backward.first_by_jensen
#check Unified.Local18.Backward.first_by_condLExp
#print axioms Unified.Local18.Backward.first_by_condLExp
#check Unified.Local18.Backward.stopping_from_q
#print axioms Unified.Local18.Backward.stopping_from_q
#check Unified.Local18.Backward.moment_from_origin
#print axioms Unified.Local18.Backward.moment_from_origin
#check Unified.Local18.Backward.heat_projection_tail
#print axioms Unified.Local18.Backward.heat_projection_tail
#check Unified.Local18.Backward.osc
#print axioms Unified.Local18.Backward.osc
#check Unified.Local18.Backward.inc_eq
#print axioms Unified.Local18.Backward.inc_eq
#check Unified.Local18.Backward.capped_osc
#print axioms Unified.Local18.Backward.capped_osc
#check Unified.Local18.Backward.unit_stopping_tail
#print axioms Unified.Local18.Backward.unit_stopping_tail
#check Unified.Local18.Backward.regular_version
#print axioms Unified.Local18.Backward.regular_version
#check Unified.Local18.Backward.max_congr
#print axioms Unified.Local18.Backward.max_congr
#check Unified.Local18.Backward.stopping_ae
#print axioms Unified.Local18.Backward.stopping_ae
#check Unified.Local18.Backward.trace_stopping
#print axioms Unified.Local18.Backward.trace_stopping
#check Unified.Local18.Backward.clock_to_stopping
#print axioms Unified.Local18.Backward.clock_to_stopping
#check Unified.Local18.Backward.bridge_descent
#print axioms Unified.Local18.Backward.bridge_descent

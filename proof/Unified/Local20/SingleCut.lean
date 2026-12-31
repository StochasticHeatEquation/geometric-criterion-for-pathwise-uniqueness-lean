import Unified.Local20.SingleDifference

/-! Remove the lower mark cutoff on the original PRM. The drift is
unchanged at fixed M. The error is exactly the omitted compensated band. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}

theorem variance_zero (a : Index) :
    Tendsto (fun ε => variance a (Ioc 0 ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f := fun ε : ℝ => (Ioc 0 ε).indicator (fun z => ‖z‖ₑ ^ 2)
  have idn (ε : ℝ) : (∫⁻ z, f ε z ∂marks a) = variance a (Ioc 0 ε) :=
    lintegral_indicator measurableSet_Ioc _
  have h : Tendsto (fun ε => ∫⁻ z, f ε z ∂marks a) (𝓝[>] (0:ℝ))
      (𝓝 (∫⁻ _z, (0 : ℝ≥0∞) ∂marks a)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence' (f 1)
    · exact Eventually.of_forall fun _ =>
        ((measurable_id.eNorm.pow_const (2:ℕ)).indicator measurableSet_Ioc).aemeasurable
    · filter_upwards [(gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε hε
      filter_upwards with z
      by_cases hz : z ∈ Ioc 0 ε
      · have hz' : z ∈ Ioc (0:ℝ) 1 := ⟨hz.1,hz.2.trans hε.le⟩
        simp [f,indicator_of_mem hz,indicator_of_mem hz']
      · simp [f,indicator_of_notMem hz]
    · rw [idn]
      exact variance_fin a one_pos
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      by_cases hz : 0 < z
      · filter_upwards [(gt_mem_nhds hz).filter_mono nhdsWithin_le_nhds] with ε hε
        exact (indicator_of_notMem (show z ∉ Ioc 0 ε from fun h => hε.not_ge h.2) _).symm
      · exact Eventually.of_forall fun ε =>
          (indicator_of_notMem (show z ∉ Ioc 0 ε from fun h => hz h.1) _).symm
  simpa only [idn,lintegral_zero] using h

omit m [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem part_sub {ε : ℝ} (hp : 0 < ε) (hl : ε < M) (G : ℝ≥0 → Ω → ℝ → ℝ) :
    part (Ioc 0 M) G - part (Ioc ε M) G = part (Ioc 0 ε) G := by
  funext z
  simp only [part,markedSlice,indicator,region,Pi.sub_apply,mem_inter_iff,mem_preimage,
    mem_ofPred_eq,mem_Ioc]
  split_ifs <;> grind

theorem omitted {ε : ℝ} (hp : 0 < ε) (hl : ε < M)
    {G : ℝ≥0 → Ω → ℝ → Hilbert} {X Y : ℝ≥0 → Ω → Hilbert}
    (j : Scalar D (Ioc 0 M) G X) (k : Scalar D (Ioc ε M) G Y) :
    Scalar D (Ioc 0 ε) G (X-Y) := by
  intro x
  have h := (j x).sub (k x)
  rw [part_sub hp hl] at h
  simp only [Pi.sub_apply,inner_sub_right]
  exact h

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cost_symm (P : Measure Ω) (X Y : Ω → Hilbert) : cost P (X-Y) = cost P (Y-X) := by
  apply lintegral_congr
  intro ω
  simp only [Pi.sub_apply,← ofReal_norm,norm_sub_rev (X ω)]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem triangle (P : Measure Ω) (X Y Z : Ω → Hilbert) (hm : Measurable (X-Y)) :
    cost P (X-Z) ≤ 2 * cost P (Y-Z) + 2 * cost P (X-Y) := by
  have h := cost_sub (Z-Y) hm P
  rw [sub_sub_sub_cancel_right,cost_symm P Z Y,add_comm] at h
  exact h

def remainder (a : Index) (B δ : ℝ) (x : ℝ≥0∞) (ε : ℝ) :=
  variance a (Ioc 0 ε) * (ENNReal.ofReal δ * ‖B‖ₑ)^2 * x

theorem remainder_zero (a : Index) (B δ : ℝ) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    Tendsto (remainder a B δ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (variance_zero a)
    (Or.inr (show (ENNReal.ofReal δ * ‖B‖ₑ)^2 ≠ ∞ by finiteness))
  have ht := ENNReal.Tendsto.mul_const h (Or.inr hx)
  simp only [zero_mul] at ht
  exact ht

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem narrow (r : Params P F a M B R c S η δ) {U : Set ℝ}
    (hm : MeasurableSet U) (hs : U ⊆ Ioc 0 M) : Params P F a M B R c U η δ :=
  {r with meas := hm, sub := hs}

set_option maxHeartbeats 800000 in
include e in
theorem estimate [Countable κ] (r : Params P F a M B R c S η δ)
    {ε : ℝ} (hp : 0 < ε) (hl : ε < M)
    (h : Solution d D M (Ioc 0 M) c W H L) (k : Solution d D M (Ioc ε M) c W V N)
    (hf : energy P η H ≠ ∞) (hv : energy P η V ≠ ∞) :
    energy P η (H-V) ≤ 4 * remainder a B δ (energy P η H) ε := by
  have rs := narrow r (measurableSet_Ioc (a := ε) (b := M))
    (fun _ hz => ⟨hp.trans hz.1,hz.2⟩)
  have px := raw_pred (input_pred (pred_view r.pred) h.pred)
  have hc := clock a r.nonneg r.radius r.coeff r.support h.pred h.mem
  obtain ⟨J,j⟩ := Tail.jump_exists d D px (region_meas rs.meas) hc
  have he := omitted (G := emit η (view c) H) (X := image η L) (Y := image η J) hp hl (scalar_discount η px measurableSet_Ioc hc h.jump)
    (scalar_discount η px rs.meas hc j)
  have hm := (image_meas η h.jump).sub (image_meas η j)
  have hb : cost P (image η L 1 - image η J 1) ≤ remainder a B δ (energy P η H) ε :=
    noise_bound e (Z := image η L - image η J) r.decay r.coeff (pred_view r.pred) h.pred hf measurableSet_Ioc
      (fun _ hz => hz.1) (variance_fin a hp) hm he
  let X := base η W + (image η L 1 - fee a M η (view c) H)
  let Y := base η W + (image η J 1 - fee a M η (view c) H)
  have xy : X - Y = image η L 1 - image η J 1 := by
    unfold X Y
    rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
  have hx : Represents P η X H := by
    filter_upwards [h.mild] with ω hω
    simp only [X,Pi.add_apply,Pi.sub_apply,base,image,fee,← map_sub,← map_add]
    filter_upwards [hω,discount_ae η
      (W ω + (L 1 ω - Cap.potential a M (linearInput (view c) (view H) ω)))] with z h1 h2
    exact h2.trans (congrArg (fun x : ℝ => w η z * x) h1)
  have hd := energy_sub h.pred hf hv
  obtain ⟨Z,l,hz⟩ := represented η k
  have hu := diff e rs h.pred k.pred hf hv hd (X := Y) ⟨J,j,rfl⟩ l
  have hv' := variance_fin a hp
  apply absorb hd (by unfold remainder; finiteness)
  refine le_trans (le_of_eq (difference hx hz).symm) ?_
  have ht := triangle P X Y Z (by rw [xy]; exact hm)
  rw [xy] at ht
  exact ht.trans (add_le_add (mul_le_mul_right hu _) (mul_le_mul_right hb _))

end Unified.Local20.Single

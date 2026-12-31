import Unified.Local20.SingleStop

/-! Glue the predictable representatives and identify a newly constructed
jump against the original driver by local uniqueness of Picard outputs. -/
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
open Past (test cutoff center obs obs_limit)
variable {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Hilbert}
variable {W' : Ω → Conv.Space}

def EqualUntil (P : Measure Ω) (τ : Ω → WithTop ℝ≥0)
    (H V : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ ω ∂P, ∀ᵐ y ∂slab, Cap.Before (τ ω) y → view H ω y = view V ω y

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_le (η : ℝ≥0) (h : EqualUntil P τ H V) :
    energy P η (stopField τ H) ≤ energy P 0 V := by
  apply lintegral_mono_ae
  filter_upwards [h] with ω hw
  apply lintegral_mono_ae
  filter_upwards [hw,slab_time_ae] with y hy ht
  by_cases hz : Cap.Before (τ ω) y
  · have he : w 0 y = 1 := by simp [w]
    rw [stopped,ite_eq_left hz,hy hz,he,one_mul]
    simp only [← ofReal_norm,norm_mul]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (norm_nonneg _) (w_unit η ht.1))) _
  · simp [stopped,hz]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_zero (η : ℝ≥0) (h : EqualUntil P τ H V) :
    energy P η (stopField τ H - stopField τ V) = 0 := by
  unfold energy
  refine le_antisymm ?_ bot_le
  rw [← lintegral_zero (μ := P)]
  apply lintegral_mono_ae
  filter_upwards [h] with ω hw
  rw [← lintegral_zero (μ := slab)]
  apply lintegral_mono_ae
  filter_upwards [hw] with y hy
  change ‖w η y * (view (stopField τ H) ω y - view (stopField τ V) ω y)‖ₑ ^ 2 ≤ 0
  by_cases hz : Cap.Before (τ ω) y <;> simp [stopped,hz,hy]

include e in
theorem same_step (r : Params P F a M B R c S η δ) (p : PredictableField F H)
    (q : PredictableField F V) (hf : energy P η H ≠ ∞) (hv : energy P η V ≠ ∞)
    (hd : energy P η (H-V) = 0)
    (j : Step d D M η S c W H X) (k : Step d D M η S c W V Y) : X =ᵐ[P] Y := by
  have hc := diff e r p q hf hv (hd.trans_ne ENNReal.zero_ne_top) j k
  rw [hd,mul_zero] at hc
  have hm : Measurable (X-Y) := by
    obtain ⟨L,j,rfl⟩ := j
    obtain ⟨N,k,rfl⟩ := k
    rw [add_sub_add_left_eq_sub]
    exact ((image_meas η j).sub (fee_meas η a M r.pred p)).sub
      ((image_meas η k).sub (fee_meas η a M r.pred q))
  filter_upwards [(lintegral_eq_zero_iff (hm.eNorm.pow_const (2:ℕ))).mp
    (le_antisymm hc bot_le)] with ω hw
  simpa [sub_eq_zero] using hw

include e in
theorem agree_map [Countable κ] (r : Params P F a M B R c S η δ)
    (hτ : IsStoppingTime F τ) (hw : Prefix P τ (base η W) (base η W'))
    (p : PredictableField F H) (hm : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab)
    (j : Step d D M η S c W H X) (k : Solution d D M S c W' V N)
    (hv : energy P 0 V ≠ ∞) (he : EqualUntil P τ H V) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂slab, Cap.Before (τ ω) y → X ω y = w η y * view H ω y := by
  have fx := ne_top_of_le_ne_top hv (cut_le η he)
  have hr : EqualUntil P τ V V := ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl
  have fy := ne_top_of_le_ne_top hv (cut_le η hr)
  have px := p.stopField hτ
  have py := k.pred.stopField hτ
  obtain ⟨A,ha,u⟩ := prefix_map r hτ p hm j (plain_mem px fx) hw
  have hr' : Prefix P τ (base η W') (base η W') :=
    ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl
  obtain ⟨Y,B,hy,hb,v⟩ := prefix_step r hτ k (plain_mem py fy) hr'
  have eq := same_step e r px py fx fy (cut_zero η he) u v
  filter_upwards [ha,hb,hy,eq,he] with ω a b y h z
  filter_upwards [a,b,y,z] with t hu hv' hx hz
  intro ht
  rw [hu ht,h,← hv' ht,hx,hz ht]
  rfl

def pasted (U : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
  limUnder atTop (fun n => U n s ω x)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem pasted_pred {U : ℕ → ℝ≥0 → Ω → ℝ → ℝ} (p : ∀ n, PredictableField F (U n)) :
    PredictableField F (pasted U) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (n : ℕ) : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => U n z.1.1 z.1.2 z.2) := p n
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h n).stronglyMeasurable)).measurable

end Unified.Local20.Single

import Unified.LinearInputs16.Drivers
import Unified.Theory10.VectorSecond
import Unified.LipWhite
import Unified.MildGaussianBase
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.WalshLine
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {f g : ScalarField Ω} {G H : Input Ω} {σ : Ω → ℝ≥0}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  (W : WhiteNoise P F)

lemma window_cost (h : FieldL2 P F T f) (ω : Ω) :
    Tail.windowEnergy 0 T f ω = ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  have hp := slice_meas (show Tail.Pred F f from h.pred) ω
  rw [Clock.spaceTime,lintegral_prod _ (hp.eNorm.pow_const _).aemeasurable]
  rfl

lemma local_window (h : FieldL2 P F T f) : LocallySquareIntegrable P (timeWindow 0 T f) := by
  apply Tail.scalar_window_local
  filter_upwards [h.mem] with ω hw
  have he := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hw.aestronglyMeasurable).mp hw
  rw [window_cost h]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using he.ne

open Classical in
def scalar (T : ℝ≥0) (f : ScalarField Ω) : ℝ≥0 → Ω → ℝ :=
  if h : FieldL2 P F T f then fun t ω =>
    Real.sqrt 2 * localIntegral W (h.pred.timeWindow 0 T) (local_window h) t ω else 0

lemma scalar_eq (h : FieldL2 P F T f) :
    scalar W T f = fun t ω =>
      Real.sqrt 2 * localIntegral W (h.pred.timeWindow 0 T) (local_window h) t ω := by
  rw [scalar,dif_pos h]

lemma scalar_bound (h : FieldL2 P F T f) :
    (∫⁻ ω, ‖scalar W T f T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  have hp := h.pred.timeWindow 0 T
  have hl := local_window h
  have hx := Gaussian.stopped_energy_le W hp hl (U := fun _ => 0) (V := fun _ => T)
    (isStoppingTime_const _ _) (isStoppingTime_const _ _) (fun _ => bot_le) T (fun _ => le_rfl)
  simp only [(localIntegral_spec W hp hl).2.1,Pi.zero_apply,mul_zero,sub_zero] at hx
  refine (le_of_eq (lintegral_congr ?_)).trans (hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · intro ω
    rw [scalar_eq W h]
    dsimp only
    symm
    rw [← sq_abs,← Real.norm_eq_abs,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  · apply lintegral_mono
    intro ω
    refine tsub_le_self.trans (le_of_eq ?_)
    rw [← Tail.scalar_energy]
    exact (Tail.energy_window 0 T f ω).trans (window_cost h ω)

lemma stop_local (p : PredictableField F f) (l : LocallySquareIntegrable P f)
    (q : PredictableField F g) (k : LocallySquareIntegrable P g)
    (hs : IsStoppingTime F (liftTime σ)) (ht : ∀ ω, σ ω ≤ T)
    (he : g = stopField (liftTime σ) f) :
    ∀ᵐ ω ∂P, localIntegral W q k T ω = localIntegral W p l (σ ω) ω := by
  subst g
  have hn (n : ℕ) := p.isStoppingTime_energyStop n
  have hm (n : ℕ) := p.memLp_energyStop (P:=P) n
  have hmk (n : ℕ) : MemLp (zeroExtendField (stopField (energyStop f n)
      (stopField (liftTime σ) f))) 2 (volume.prod (P.prod volume)) := by
    have hx : stopField (energyStop f n) (stopField (liftTime σ) f) =
        stopField (liftTime σ) (stopField (energyStop f n) f) := by
      funext s ω y
      simp only [stopField]
      split_ifs <;> rfl
    rw [hx]
    exact stopField_memLp hs (hm n)
  have comm (n : ℕ) :
      integralUpTo W (q.stopField (hn n)) (hmk n) T =
      integralUpTo W ((p.stopField (hn n)).stopField hs) (stopField_memLp hs (hm n)) T := by
    congr 1
    funext s ω y
    simp only [stopField]
    split_ifs <;> rfl
  have hx := (localIntegral_spec W p l).1
  filter_upwards [(l.isLocalizingSequence p).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q k (hn n) (hmk n) T,
    ae_all_iff.mpr fun n => integralUpTo_stopped_ae W (p.stopField (hn n)) (hm n) hs
      (hx.2 n) (continuous_stopped_path _ hx.1) T] with ω hw ha hb
  obtain ⟨n,h⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have ht' := WithTop.coe_le_coe.mpr (ht ω)
  rw [ha n h.le,comm n,hb n]
  rw [stoppedProcess_eq_of_ge (τ:=liftTime σ) (i:=T) (ω:=ω) ht']
  exact stoppedProcess_eq_of_le (τ:=energyStop f n) (ω:=ω) (i:=σ ω) (ht'.trans h.le)

lemma scalar_stop (h : FieldL2 P F T f) (hs : IsStoppingTime F (liftTime σ))
    (ht : ∀ ω, σ ω ≤ T) :
    ∀ᵐ ω ∂P, scalar W T (stopField (liftTime σ) f) T ω = scalar W T f (σ ω) ω := by
  have hg : FieldL2 P F T (stopField (liftTime σ) f) := by
    have hp := h.pred.stopField hs
    refine ⟨hp,?_⟩
    filter_upwards [h.mem] with ω hw
    refine hw.mono (slice_meas (show Tail.Pred F _ from hp) ω).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [slice,stopField]
    split <;> simp
  have he : timeWindow 0 T (stopField (liftTime σ) f) =
      stopField (liftTime σ) (timeWindow 0 T f) := by
    funext s ω x
    simp only [timeWindow,stopField]
    split_ifs <;> rfl
  rw [scalar_eq W hg,scalar_eq W h]
  filter_upwards [stop_local W (h.pred.timeWindow 0 T) (local_window h)
    (hg.pred.timeWindow 0 T) (local_window hg) hs ht he] with ω hw
  exact congrArg (Real.sqrt 2 * ·) hw

lemma clip (h : InputL2 P F T G) : InputL2 P F T (Tail.window 0 T G) := by
  have hp : Tail.Pred F (Tail.window 0 T G) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
      (Picard.predictable_time (F := F)).comp measurable_fst
    exact Measurable.ite (ht measurableSet_Ioc) h.pred measurable_const
  refine ⟨hp,?_⟩
  filter_upwards [h.mem] with ω hw
  refine hw.mono (slice_meas hp ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [slice,Tail.window]
  split <;> simp

def vector (T : ℝ≥0) (G : Input Ω) :=
  Tail.walshMap Conv.basis W T (Tail.window 0 T G)

lemma test (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, ⟪x,vector W T G T ω⟫ = scalar W T (coord x G) T ω := by
  have hj := (Tail.walshMap_spec Conv.basis W (clip h).pred (clip h).clock_two).scalarize x
  have he : (fun t ω y => ⟪x,Tail.window 0 T (Tail.window 0 T G) t ω y⟫) =
      timeWindow 0 T (coord x G) := by
    funext t ω y
    by_cases ht : t ∈ Ioc (0:ℝ≥0) T <;> simp [coord,Tail.window,timeWindow,ht]
  rw [he] at hj
  obtain ⟨_,_,hj⟩ := hj
  rw [scalar_eq W (h.coord_mem x)]
  exact hj.mono fun ω hw => hw T

lemma sub (h : InputL2 P F T G) (k : InputL2 P F T H) :
    ∀ᵐ ω ∂P, vector W T (G-H) T ω = vector W T G T ω - vector W T H T ω := by
  have d : InputL2 P F T (G-H) := by
    refine ⟨h.pred.sub k.pred,?_⟩
    filter_upwards [h.mem,k.mem] with ω hu hv using hu.sub hv
  have eq (x : Space) : ∀ᵐ ω ∂P, ⟪x,vector W T G T ω⟫ - ⟪x,vector W T H T ω⟫ =
      ⟪x,vector W T (G-H) T ω⟫ := by
    have e := Unified.Couple.white_before (t:=T)
      (show IsStoppingTime F (fun _ => (T : WithTop ℝ≥0)) from isStoppingTime_const _ _)
      (Tail.walshMap_spec Conv.basis W (clip h).pred (clip h).clock_two)
      (Tail.walshMap_spec Conv.basis W (clip k).pred (clip k).clock_two)
      (Tail.walshMap_spec Conv.basis W (clip d).pred (clip d).clock_two) x
      (by
        intro s ω y
        by_cases hs : s ≤ T
        · simp only [Tail.window,mem_Ioc,hs,WithTop.coe_le_coe,and_true,ite_true,Pi.sub_apply]
          split <;> simp [inner_sub_right]
        · have hst : ¬ (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
            fun hst => hs (WithTop.coe_le_coe.mp hst)
          refine Eq.trans ?_ (if_neg hst).symm
          simp [Tail.window,hs])
      (by intro s ω y hs; simp [Tail.window,hs.not_ge])
    exact e.mono fun _ hw => hw le_rfl
  filter_upwards [ae_all_iff.mpr fun i => eq (Conv.basis i)] with ω hω
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_sub_right,hω i]

set_option maxHeartbeats 900000 in
lemma vector_bound (h : InputL2 P F T G) :
    (∫⁻ ω, ‖vector W T G T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have hp : Measurable (vector W T G T) :=
    ((Tail.walshMap_spec Conv.basis W (clip h).pred (clip h).clock_two).1 T).mono (F.le _) le_rfl
  have hc (i : Conv.indices) : Measurable (fun ω => ‖⟪Conv.basis i,vector W T G T ω⟫‖ₑ ^ 2) :=
    ((show Continuous (fun v : Space => ⟪Conv.basis i,v⟫) by fun_prop).measurable.comp hp).eNorm.pow_const _
  have hm (i : Conv.indices) : Measurable (fun z : Ω × Plane =>
      ‖slice (coord (Conv.basis i) G) z.1 z.2‖ₑ ^ 2) :=
    (Tail.Pred.meas (H:=coord (Conv.basis i) G) (h.coord_mem _).pred).eNorm.pow_const _
  have hz (i : Conv.indices) : Measurable (fun ω =>
      ∫⁻ p, ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) :=
    (hm i).lintegral_prod_right'
  have hs : (∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) =
      ∑' i, ∫⁻ ω, ∫⁻ p, ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P := by
    rw [← lintegral_tsum (fun i => (hz i).aemeasurable)]
    apply lintegral_congr
    intro ω
    have hm' (i : Conv.indices) : Measurable (fun p =>
        ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2) := (slice_meas (show Tail.Pred F (coord (Conv.basis i) G) from
          (h.coord_mem _).pred) ω).eNorm.pow_const _
    rw [← lintegral_tsum (fun i => (hm' i).aemeasurable)]
    exact lintegral_congr fun p => Theory10.parseval_en Conv.basis (slice G ω p)
  refine (lintegral_congr (μ:=P) (fun ω =>
    Theory10.parseval_en Conv.basis (vector W T G T ω))).le.trans ?_
  rw [lintegral_tsum (fun i => (hc i).aemeasurable),hs,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (scalar_bound W (h.coord_mem (Conv.basis i)))
  filter_upwards [test W h (Conv.basis i)] with ω hw
  rw [hw]

def integral (T : ℝ≥0) : Integral P F T where
  vector := vector W T
  scalar := scalar W T
  a := 2
  variance := by intro G h _; simpa using vector_bound W h
  scalar_variance := by intro f h _; simpa using scalar_bound W h
  sub _ _ h k := sub W h k
  test _ h x := test W h x
  stop _ h _ hs ht := scalar_stop W h hs ht

theorem spec (T : ℝ≥0) : WhiteScalar (integral W T) W := by
  refine ⟨rfl,fun f h => ⟨h.pred.timeWindow 0 T,local_window h,?_⟩⟩
  intro t _
  change scalar W T f t =ᵐ[P] _
  rw [scalar_eq W h]

theorem linear_white {D : Set ℝ} {A : Heat} (R : Rows A)
    {b c u : ScalarField Ω} {L C : ℝ}
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    let Y := K (integral W T) R b c u
    FieldL2 P F T Y ∧
    (∀ᵐ ω ∂P, slice Y ω =ᵐ[Clock.spaceTime T]
      value A c u (Group16Stop.white W A T b u) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η u ≠ ∞ →
      normη P T η Y ≤ ENNReal.ofReal
        (Real.sqrt coeff * Real.sqrt 2 * L * η ^ (-(1/4):ℝ) + 2*C/η) * normη P T η u := by
  intro Y
  have hw := spec W T
  obtain ⟨hm,_,he⟩ := linear_mild_inputs (integral W T) hw.adapt R hb hc hu
  refine ⟨hm,hw.same_terminal R hb hc hu,?_⟩
  simpa only [hw.1,NNReal.coe_ofNat] using he
end Unified.LinearInputs16.WalshLine

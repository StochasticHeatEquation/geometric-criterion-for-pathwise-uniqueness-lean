import L13Walsh
import OrderRank

/- Smooth coordinate martingales on the original filtered probability
   space. Each coordinate is an actual local integral on W. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open OrderChain.Smooth (Frame)
open OrderChain.SpatialInput (project)
set_option maxHeartbeats 750000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0}

lemma toLp (i : Fin R.width) : (R.mem i).toLp _ = R.v i := by
  apply Lp.ext
  exact (R.mem i).coeFn_toLp.trans (R.rep i).symm

lemma square (i : Fin R.width) : (∫⁻ y, ‖R.e i y‖ₑ ^ 2) = 1 := by
  rw [← lp_sq (R.mem i).aestronglyMeasurable,← Lp.eNorm_toLp (R.mem i),
    toLp,← ofReal_norm,R.ortho.1 i]
  simp

lemma orthogonal (i j : Fin R.width) :
    (∫ y, R.e i y * R.e j y) = if i = j then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp R.ortho i j,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.rep i,R.rep j] with y hi hj
  rw [Real.inner_apply,hi,hj]

def basisField (i : Fin R.width) : ScalarField Ω := fun _ _ => R.e i

lemma fixes (i : Fin R.width) :
    project R (basisField (Ω:=Ω) R i) = basisField R i := by
  have hc (j : Fin R.width) : Rows.coeff R (R.e i) j = if j = i then 1 else 0 := by
    simp only [Rows.coeff,smul_eq_mul,orthogonal]
  funext s ω y
  simp [project,basisField,Rows.row,hc]

lemma pred (i : Fin R.width) : PredictableField F (basisField R i) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (R.meas i).comp (measurable_snd (α:=ℝ≥0 × Ω))

lemma field (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (i : Fin R.width) :
    FieldL2 P F T (basisField R i) := by
  refine ⟨pred R i,?_⟩
  filter_upwards with ω
  have hp := slice_meas (show Tail.Pred F (basisField R i) from pred R i) ω
  have h : (∫⁻ p, ‖slice (basisField R i) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) = T := by
    rw [Clock.spaceTime,lintegral_prod _ (hp.eNorm.pow_const (2:ℕ)).aemeasurable]
    simp [slice,basisField,square,Real.volume_Ioc]
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hp.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,h] using ENNReal.coe_lt_top (r:=T)

lemma window_energy (i : Fin R.width) (s t : ℝ≥0) (ω : Ω) :
    Tail.windowEnergy s t (basisField R i) ω = ENNReal.ofReal ((t:ℝ)-s) := by
  simp [Tail.windowEnergy,basisField,square,Real.volume_Ioc]

lemma path_energy (i : Fin R.width) (t : ℝ≥0) (ω : Ω) :
    pathEnergy (basisField R i) t ω = t := by
  simp [pathEnergy,spatialEnergy,basisField,eNorm_pow,square,Real.volume_Ioc]

lemma local_mem (P : Measure Ω) (i : Fin R.width) :
    LocallySquareIntegrable P (basisField R i) := by
  intro t
  exact ae_of_all _ fun ω => by rw [path_energy]; exact ENNReal.coe_ne_top

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

def beta (i : Fin R.width) : ℝ≥0 → Ω → ℝ :=
  localIntegral W (pred R i) (local_mem R P i)

lemma continuous (i : Fin R.width) (ω : Ω) : Continuous (fun t => beta R W i t ω) :=
  (localIntegral_spec W (pred R i) (local_mem R P i)).1.1 ω

lemma at_zero (i : Fin R.width) : beta R W i 0 = 0 :=
  (localIntegral_spec W (pred R i) (local_mem R P i)).2.1

lemma adapted (i : Fin R.width) : StronglyAdapted F (beta R W i) :=
  (localIntegral_spec W (pred R i) (local_mem R P i)).2.2.1

lemma local_martingale (i : Fin R.width) :
    Locally (fun Z => Martingale Z F P) F (beta R W i) P :=
  (localIntegral_spec W (pred R i) (local_mem R P i)).2.2.2.1

lemma window_ext (i : Fin R.width) (s t : ℝ≥0) (r : ℝ) (ω : Ω) (y : ℝ) :
    zeroExtendField (timeWindow s t (basisField R i)) (r,ω,y) =
      if r ∈ Ioc (s:ℝ) (t:ℝ) then R.e i y else 0 := by
  have hs : 0 ≤ (s:ℝ) := s.val_nonneg
  simp only [zeroExtendField,timeWindow,basisField,mem_Ioc,
    Real.lt_toNNReal_iff_coe_lt,Real.toNNReal_le_iff_le_coe]
  split_ifs <;> first | rfl | grind

include F in
lemma total (i : Fin R.width) (s t : ℝ≥0) :
    (∫⁻ p, ‖zeroExtendField (timeWindow s t (basisField R i)) p ^ 2‖ₑ
      ∂(volume.prod (P.prod volume))) = ENNReal.ofReal ((t:ℝ)-s) := by
  rw [((pred R (F:=F) i).timeWindow s t).totalEnergy_eq]
  have e (ω : Ω) (r : ℝ) : (∫⁻ y : ℝ,
      ‖zeroExtendField (timeWindow s t (basisField R i)) (r,ω,y) ^ 2‖ₑ) =
      (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => (1:ℝ≥0∞)) r := by
    by_cases h : r ∈ Ioc (s:ℝ) (t:ℝ)
    · simp only [window_ext,ite_eq_left h,indicator_of_mem h,eNorm_pow,square]
    simp only [window_ext,ite_eq_right h,indicator_of_notMem h,zero_pow (by decide : (2:ℕ) ≠ 0),
      eNorm_zero,lintegral_zero]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioc]
  simp [Real.volume_Ioc]

include F in
lemma global (i : Fin R.width) (s t : ℝ≥0) :
    MemLp (zeroExtendField (timeWindow s t (basisField R i))) 2
      (volume.prod (P.prod volume)) := by
  have hm := ((pred R (F:=F) i).timeWindow s t).measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  exact ⟨(hm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
    ((total R (F:=F) (P:=P) i s t).trans_lt ENNReal.ofReal_lt_top)⟩

lemma stop_eq (T : ℝ≥0) (f : ScalarField Ω) :
    stopField (fun _ => (T : WithTop ℝ≥0)) f = timeWindow 0 T f := by
  funext s ω y
  simp only [stopField,timeWindow,mem_Ioc,WithTop.coe_le_coe]

lemma finite (i : Fin R.width) (ht : t ≤ T) :
    beta R W i t =ᵐ[P] integralUpTo W ((pred R i).timeWindow 0 T)
      (global R (P:=P) (F:=F) i 0 T) t := by
  let τ := fun _ : Ω => (T : WithTop ℝ≥0)
  have hs : IsStoppingTime F τ := isStoppingTime_const F T
  have hf : MemLp (zeroExtendField (stopField τ (basisField R i))) 2
      (volume.prod (P.prod volume)) := by
    unfold τ
    rw [stop_eq]
    exact global R (P:=P) (F:=F) i 0 T
  have he := Unified.Gaussian.localIntegral_agrees_stop W (pred R i) (local_mem R P i) hs hf t
  filter_upwards [he] with ω hw
  refine (hw (WithTop.coe_le_coe.mpr ht)).trans ?_
  exact congrArg (fun z : Lp ℝ 2 P => z ω) (by
    congr 1
    exact stop_eq T (basisField (Ω:=Ω) R i))

end OrderChain.Coordinate
#check OrderChain.Coordinate.beta
#print axioms OrderChain.Coordinate.finite

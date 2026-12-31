import L13Cov

/- Agreement of the projected Walsh integral and the finite sum of
   coordinate increments for elementary predictable inputs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Coordinate
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 750000

variable (R : Frame) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0} {A : Set Ω} {f : ℝ → ℝ}

def elementary (s t : ℝ≥0) (A : Set Ω) (f : ℝ → ℝ) : ScalarField Ω :=
  Tail.mask A (Tail.window s t (fun _ _ => f))

open Classical in
lemma elementary_value (s t q : ℝ≥0) (A : Set Ω) (f : ℝ → ℝ) (ω : Ω) :
    elementary s t A f q ω = if ω ∈ A ∧ q ∈ Ioc s t then f else 0 := by
  classical
  funext y
  simp only [elementary,Tail.mask,Tail.window,indicator]
  split_ifs <;> first | rfl | grind

lemma project_elementary (s t : ℝ≥0) (A : Set Ω) (f : ℝ → ℝ) :
    SpatialInput.project R (elementary s t A f) =
      elementary s t A (OrderChain.Rows.row R f) := by
  funext q ω
  rw [SpatialInput.project,elementary_value,elementary_value]
  split
  · rfl
  exact OrderChain.Rows.zero R

lemma elementary_mem (P : Measure Ω) (ha : MeasurableSet[F s] A)
    (hf : Measurable f) (h2 : MemLp f 2 volume) (t T : ℝ≥0) :
    FieldL2 P F T (elementary s t A f) := by
  have hp : PredictableField F (fun _ _ => f) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact hf.comp (measurable_snd (α:=ℝ≥0 × Ω))
  have he : Tail.Pred F (elementary s t A f) := Tail.scalar_mask_window_pred hp ha t
  refine ⟨he,?_⟩
  filter_upwards with ω
  have hw : MemLp (fun p : ℝ × ℝ => f p.2) 2 (Clock.spaceTime T) := by
    have hm : Measurable (fun p : ℝ × ℝ => f p.2) := hf.comp measurable_snd
    have hz : (∫⁻ p : ℝ × ℝ, ‖f p.2‖ₑ ^ 2 ∂Clock.spaceTime T) ≠ ∞ := by
      rw [Clock.spaceTime,lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
      simp only [lintegral_const,Measure.restrict_apply_univ,← lp_sq h2.aestronglyMeasurable]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top h2.eLpNorm_lt_top.ne)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using lt_top_iff_ne_top.mpr hz
  refine hw.mono (slice_meas he ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [slice,elementary_value]
  split <;> simp

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

theorem read_closure {g : ScalarField Ω} (hg : FieldL2 P F T g)
    (x : (elementarySubspace P F).topologicalClosure)
    (hx : (x.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
      zeroExtendField (timeWindow 0 T g)) :
    WalshLine.scalar W T g T =ᵐ[P] fun ω => Real.sqrt 2 * closureIntegral W x ω := by
  let τ := fun _ : Ω => (T : WithTop ℝ≥0)
  have hs : IsStoppingTime F τ := isStoppingTime_const F T
  have hp := hg.pred.timeWindow 0 T
  have hf := (Lp.memLp x.val).ae_eq hx
  have e : integralUpTo W hp hf T = closureIntegral W x := by
    unfold integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp hf 0 T).toLp _ = x.val
    apply Lp.ext
    refine (timeWindow_memLp hf 0 T).coeFn_toLp.trans (EventuallyEq.trans ?_ hx.symm)
    filter_upwards with p
    simp only [zeroExtendField,timeWindow]
    split_ifs <;> rfl
  rw [WalshLine.scalar_eq W hg]
  filter_upwards [Unified.Gaussian.localIntegral_agrees_stop W hp (WalshLine.local_window hg)
    hs (stopField_memLp hs hf) T,Unified.Gaussian.integralUpTo_agrees_stop W hp hf hs T]
    with ω h1 h2
  apply congrArg (Real.sqrt 2 * ·)
  exact (h1 le_rfl).trans ((h2 le_rfl).symm.trans (congrArg (fun z : Lp ℝ 2 P => z ω) e))

lemma input_expansion (s : ℝ≥0) (ht : t ≤ T) (A : Set Ω) (f : ℝ → ℝ) (p : ℝ × Ω × ℝ) :
    zeroExtendField (timeWindow 0 T (SpatialInput.project R (elementary s t A f))) p =
      ∑ i, OrderChain.Rows.coeff R f i * masked R i s t A p := by
  classical
  rw [project_elementary]
  rcases p with ⟨r,ω,y⟩
  have hs : (0:ℝ≥0) ≤ s := bot_le
  by_cases h : ω ∈ A
  · by_cases k : r.toNNReal ∈ Ioc s t
    · have h0 : 0 ≤ r := (Real.toNNReal_pos.mp (lt_of_le_of_lt hs k.1)).le
      have hT : r.toNNReal ∈ Ioc 0 T := ⟨lt_of_le_of_lt hs k.1,k.2.trans ht⟩
      simp only [zeroExtendField,ite_eq_left h0,timeWindow,ite_eq_left hT,elementary_value,
        ite_eq_left (And.intro h k),masked,indicator_of_mem (show (r,ω,y) ∈
          {p : ℝ × Ω × ℝ | p.2.1 ∈ A} from h),slab,ite_eq_left k,OrderChain.Rows.row,
        basisField,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hn : ¬(ω ∈ A ∧ r.toNNReal ∈ Ioc s t) := fun hh => k hh.2
    simp only [zeroExtendField,timeWindow,elementary_value,ite_eq_right hn,Pi.zero_apply,
      masked,indicator_of_mem (show (r,ω,y) ∈ {p : ℝ × Ω × ℝ | p.2.1 ∈ A} from h),
      slab,ite_eq_right k,ite_self,mul_zero,Finset.sum_const_zero]
  have hn : ¬(ω ∈ A ∧ r.toNNReal ∈ Ioc s t) := fun hh => h hh.1
  simp only [zeroExtendField,timeWindow,elementary_value,ite_eq_right hn,Pi.zero_apply,
    masked,indicator_of_notMem (show (r,ω,y) ∉ {p : ℝ × Ω × ℝ | p.2.1 ∈ A} from h),
    ite_self,mul_zero,Finset.sum_const_zero]

theorem elementary_read (hst : s ≤ t) (ht : t ≤ T)
    (ha : MeasurableSet[F s] A) (hf : Measurable f) (h2 : MemLp f 2 volume) :
    (SpatialInput.integral R W T).scalar (elementary s t A f) T =ᵐ[P] fun ω =>
      Real.sqrt 2 * ∑ i, OrderChain.Rows.coeff R f i * A.indicator (inc R W i s t) ω := by
  let c := OrderChain.Rows.coeff R f
  choose x hx hy using fun i => event_read R W i hst ha
  let X := ∑ i, c i • x i
  have hs : (X.val : ℝ × Ω × ℝ → ℝ) =ᵐ[volume.prod (P.prod volume)]
      zeroExtendField (timeWindow 0 T (SpatialInput.project R (elementary s t A f))) := by
    have hv : X.val = ∑ i, c i • (x i).val := by
      simp only [X,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    rw [hv]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hx,ae_all_iff.mpr fun i =>
      Lp.coeFn_smul (c i) (x i).val] with p hp hq
    rw [input_expansion R s ht A f p]
    apply Finset.sum_congr rfl
    intro i _
    rw [hq i,Pi.smul_apply,hp i]
    rfl
  have he := read_closure W (SpatialInput.field R (elementary_mem P ha hf h2 t T)) X hs
  change WalshLine.scalar W T (SpatialInput.project R (elementary s t A f)) T =ᵐ[P] _
  refine he.trans ?_
  have hv : closureIntegral W X = ∑ i, c i • closureIntegral W (x i) := by
    simp only [X,map_sum,map_smul]
  rw [hv]
  filter_upwards [ae_all_iff.mpr hy, Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => c i • closureIntegral W (x i)),ae_all_iff.mpr fun i =>
      Lp.coeFn_smul (c i) (closureIntegral W (x i))] with ω hw hsum hq
  rw [hsum]
  apply congrArg (Real.sqrt 2 * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [hq i,Pi.smul_apply,hw i]
  rfl

end OrderChain.Coordinate
#check OrderChain.Coordinate.elementary_read
#print axioms OrderChain.Coordinate.elementary_read

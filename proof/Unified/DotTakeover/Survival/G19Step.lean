import Unified.DotTakeover.Survival.G19Maximum
import Unified.DotTakeover.Survival.G19Poles

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

variable {d j k C : ℝ} {n : ℕ}

def remTime (t : ℝ) (n : ℕ) := t * stepTime n
def pastTime (t : ℝ) (n : ℕ) := t - remTime t n
def stageSet (J : Set ℝ) (R t : ℝ) (n : ℕ) := enlarge J R (remTime t n)
def amount (X : Paths.Process Ω) (J : Set ℝ) (R t : ℝ) (n : ℕ) :=
  heatAt X t (stageSet J R t n) (pastTime t n)
def level (t k d j C : ℝ) (n : ℕ) := t^(k+1/2) * barrier d j C n
def stageExit (X : Paths.Process Ω) (J : Set ℝ) (R t k d j C : ℝ) (n : ℕ) :=
  crossing X t (remTime t n) (stageSet J R t n) (level t k d j C n)
def sliceTime (t : ℝ) (n : ℕ) (u : ℝ) := pastTime t n + t*u
def timeSlab (n : ℕ) := Ioc 0 (stepTime n / 2)
def averageSpace (P : Measure Ω) (E : Set Ω) (n : ℕ) :=
  (volume.restrict (timeSlab n)).prod (P.restrict E)
def slabRead (X : Paths.Process Ω) (A : Set ℝ) (t k : ℝ) (n : ℕ) (p : ℝ × Ω) :=
  (t^(k+1/2))⁻¹ * heatAt X t A (sliceTime t n p.1) p.2

theorem rem_pos (ht : 0 < t) (n) : 0 < remTime t n := mul_pos ht (stepTime_pos n)
theorem rem_le (ht : 0 < t) (n) : remTime t n ≤ t :=
  mul_le_of_le_one_right ht.le (stepTime_le n)
theorem rem_succ (t : ℝ) (n) : remTime t (n+1) = remTime t n/2 := by
  unfold remTime stepTime
  rw [pow_succ,← mul_assoc,div_eq_mul_inv]

theorem past_bounds (ht : 0 < t) (n) : 0 ≤ pastTime t n ∧ pastTime t n < t :=
  ⟨sub_nonneg.mpr (rem_le ht n),sub_lt_self _ (rem_pos ht n)⟩

theorem stage_time (ht : 0 < t) {u : ℝ} (hu : u ∈ timeSlab n) :
    sliceTime t n u ∈ Icc (pastTime t n) (pastTime t (n+1)) := by
  have h := mul_le_mul_of_nonneg_left hu.2 ht.le
  rw [sliceTime,pastTime,pastTime,rem_succ,remTime]
  constructor <;> linarith only [h,mul_pos ht hu.1]

theorem amount_eq (X : Paths.Process Ω) (J : Set ℝ) (R t : ℝ) (n : ℕ) (w : Ω) :
    amount X J R t n w = gapPair (X (pastTime t n).toNNReal w) (remTime t n) (stageSet J R t n) := by
  unfold amount heatAt
  rw [show t-pastTime t n = remTime t n by unfold pastTime; ring]

theorem stage_meas (J : Set ℝ) (R t : ℝ) (n) : MeasurableSet (stageSet J R t n) :=
  isOpen_Ioo.add_left.measurableSet

theorem stage_fin (ne : J.Nonempty) (w : shortWidth J t) (R : ℝ) (n : ℕ) :
    volume (stageSet J R t n) ≠ ∞ := by
  obtain ⟨a,sub⟩ := short_hull ne w
  let b := 4*R*Real.sqrt (remTime t n)
  have h : stageSet J R t n ⊆ Icc (a-b) (a+Real.sqrt t+b) := by
    rintro _ ⟨z,hz,u,⟨l,r⟩,rfl⟩
    change -b < u at l
    change u < b at r
    obtain ⟨h₁,h₂⟩ := sub hz
    constructor <;> linarith
  exact measure_ne_top_of_subset h (by finiteness)

theorem stage_sub (ht : 0 < t) (hr : 0 < R) (J : Set ℝ) (n : ℕ) :
    J ⊆ stageSet J R t n := by
  have p := mul_pos (show 0 < 4*R by positivity) (Real.sqrt_pos.mpr (rem_pos ht n))
  exact fun x hx => ⟨x,hx,0,⟨neg_lt_zero.mpr p,p⟩,add_zero _⟩

theorem stage_dec (ht : 0 < t) (hr : 0 < R) (J : Set ℝ) (n : ℕ) :
    stageSet J R t (n+1) ⊆ stageSet J R t n := by
  have p := rem_pos ht n
  have le : remTime t (n+1) ≤ remTime t n := by rw [rem_succ]; linarith
  have b := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le) (show 0 ≤ 4*R by positivity)
  rintro _ ⟨z,hz,u,hu,rfl⟩
  exact ⟨z,hz,u,Ioo_subset_Ioo (neg_le_neg b) b hu,rfl⟩

theorem level_pos (ht : 0 < t) (hc : 0 < C) (k d j : ℝ) (n) :
    0 < level t k d j C n := by
  have := barrier_pos hc d j
  unfold level barrier stepRatio
  positivity

theorem exit_meas [F.IsComplete P] (h : ReadPaths P F X μ) (ht : 0 < t) (ne : J.Nonempty)
    (w : shortWidth J t) (R k d j C : ℝ) (n : ℕ) :
    MeasurableSet[F (pastTime t (n+1)).toNNReal] (stageExit X J R t k d j C n) := by
  rw [pastTime,rem_succ]
  exact crossing_meas h (rem_pos ht n) (rem_le ht n) (stage_fin ne w R n) _

theorem first_third_stage [F.IsComplete P] (h : ReadPaths P F X μ)
    (ht : 0 < t) (ne : J.Nonempty) (hj : J.OrdConnected) (w : shortWidth J t)
    (hr : 0 < R) (hc : 0 < C) (k d j : ℝ) (n : ℕ) :
    let G := F (pastTime t n).toNNReal
    let M := amount X J R t n
    let U := stageExit X J R t k d j C n
    (P[U.indicator (fun _ => (1:ℝ)) | G] ≤ᵐ[P] fun w => M w / level t k d j C n) ∧
    P[endRead X t J | G] ≤ᵐ[P] M :=
  first_third h (rem_pos ht n) (rem_le ht n) (stage_meas J R t n) (stage_fin ne w R n)
    hj.measurableSet (stage_sub ht hr J n) (level_pos ht hc k d j n)

/-- The remaining input consists of a joint measurability/integrability
requirement and a tilted moment of the actual two heat readings on every
past event. Neither exit probabilities nor conditional contraction occur. -/
def SlabInput (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (J : Set ℝ)
    (R t k d j C : ℝ) (n : ℕ) : Prop :=
  ∀ E : Set Ω, MeasurableSet[F (pastTime t n).toNNReal] E →
    let W := averageSpace P E n
    let H := slabRead X (stageSet J R t n) t k n
    let G := slabRead X (stageSet J R t (n+1)) t k n
    let M := (t^(k+1/2))⁻¹ * (∫ w in E, amount X J R t n w ∂P)
    Integrable H W ∧ Integrable (capped H G (barrier d j C n)) W ∧ poleBound W H G d j C M n

theorem heat_mono (ν : FM) (hr : 0 < r) (sub : J ⊆ A) :
    gapPair ν r J ≤ gapPair ν r A := by
  refine integral_mono (power_heat_integrable ν hr J) (power_heat_integrable ν hr A) ?_
  intro x
  exact setIntegral_mono_set (integrable_heatKernel_sub hr x).integrableOn
    (ae_of_all _ fun _ => heatKernel_nonneg _ _) (Eventually.of_forall fun _ hx => sub hx)

theorem early_mean (h : ReadingLaw P F X μ) (ht : 0 < t) (ha : MeasurableSet A)
    {E : Set Ω} (me : MeasurableSet[F (pastTime t n).toNNReal] E)
    {u : ℝ} (hu : u ∈ timeSlab n) :
    (∫ w in E, heatAt X t A (sliceTime t n u) w ∂P) =
      ∫ w in E, heatAt X t A (pastTime t n) w ∂P := by
  obtain ⟨l,b⟩ := stage_time ht hu
  have hn := past_bounds ht n
  exact (h.mean _ _ (hn.1.trans l) (b.trans_lt (past_bounds ht _).2) A ha E
    (F.mono (Real.toNNReal_mono l) E me)).trans (h.mean _ _ hn.1 hn.2 A ha E me).symm

theorem early_minor [F.IsComplete P] (h : ReadPaths P F X μ) (ht : 0 < t)
    (ne : J.Nonempty) (w : shortWidth J t) {E : Set Ω}
    (me : MeasurableSet[F (pastTime t n).toNNReal] E)
    {u : ℝ} (hu : u ∈ timeSlab n) (R k d j C : ℝ) :
    let H := slabRead X (stageSet J R t n) t k n
    let G := slabRead X (stageSet J R t (n+1)) t k n
    let U := stageExit X J R t k d j C n
    (t^(k+1/2))⁻¹ * (∫ ω in E ∩ Uᶜ, amount X J R t (n+1) ω ∂P) ≤
      ∫ ω in E, capped H G (barrier d j C n) (u,ω) ∂P := by
  let A := stageSet J R t n
  let A' := stageSet J R t (n+1)
  let v := sliceTime t n u
  let U := stageExit X J R t k d j C n
  let a := t^(k+1/2)
  have pa : 0 < a := Real.rpow_pos_of_pos ht _
  let D := {ω | a⁻¹ * heatAt X t A v ω ≤ barrier d j C n}
  obtain ⟨l,b⟩ := stage_time ht hu
  have nv := (past_bounds ht n).1.trans l
  have vt := b.trans_lt (past_bounds ht _).2
  have mv : Measurable[F v.toNNReal] (heatAt X t A v) :=
    (pair_meas (sub_pos.mpr vt) A).comp (h.1.ad _)
  have md : MeasurableSet[F v.toNNReal] D :=
    measurableSet_le (measurable_const.mul mv) measurable_const
  have sub : E ∩ Uᶜ ⊆ E ∩ D := by
    rintro ω ⟨e,good⟩
    refine ⟨e,?_⟩
    change a⁻¹ * heatAt X t A v ω ≤ _
    rw [inv_mul_le_iff₀ pa]
    by_contra! high
    apply good
    intro c hc
    refine ⟨v,⟨l,?_⟩,hc.trans high⟩
    rw [pastTime,rem_succ] at b
    exact b
  have me' := (F.mono (Real.toNNReal_mono l) E me).inter md
  have bn := past_bounds ht (n+1)
  have cmp : (∫ ω in E ∩ Uᶜ, amount X J R t (n+1) ω ∂P) ≤
      ∫ ω in E ∩ D, heatAt X t A' v ω ∂P := by
    refine (setIntegral_mono_set (h.1.current _ _ bn.1 bn.2 A' (stage_meas ..)).integrableOn
      (ae_of_all _ fun _ => charge_nonneg _ _ _) (Eventually.of_forall fun _ hx => sub hx)).trans_eq ?_
    exact (h.1.mean _ _ bn.1 bn.2 A' (stage_meas ..) _
      (F.mono (Real.toNNReal_mono b) _ me')).trans
      (h.1.mean _ _ nv vt A' (stage_meas ..) _ me').symm
  have eq (ω) : capped (slabRead X A t k n) (slabRead X A' t k n) (barrier d j C n) (u,ω) =
      D.indicator (fun z => a⁻¹ * heatAt X t A' v z) ω := by
    classical
    simp only [capped,Set.indicator,mem_setOf_eq,slabRead,D,v,a]
  dsimp only
  change a⁻¹ * _ ≤ ∫ ω in E, capped (slabRead X A t k n)
    (slabRead X A' t k n) (barrier d j C n) (u,ω) ∂P
  simp_rw [eq]
  rw [setIntegral_indicator (F.le _ _ md),integral_const_mul]
  exact mul_le_mul_of_nonneg_left cmp (inv_pos.mpr pa).le

set_option maxHeartbeats 1500000 in
theorem contraction_past [F.IsComplete P] (h : ReadPaths P F X μ)
    (ht : 0 < t) (ne : J.Nonempty) (w : shortWidth J t)
    (hr : 0 < R) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (input : SlabInput P F X J R t k d j C n)
    {E : Set Ω} (me : MeasurableSet[F (pastTime t n).toNNReal] E) :
    (∫ ω in E ∩ (stageExit X J R t k d j C n)ᶜ, amount X J R t (n+1) ω ∂P) ≤
      6 * smallFee d * (∫ ω in E, amount X J R t n ω ∂P) := by
  let a := (t^(k+1/2))⁻¹
  let A := stageSet J R t n
  let A' := stageSet J R t (n+1)
  let H := slabRead X A t k n
  let G := slabRead X A' t k n
  let W := averageSpace P E n
  let U := stageExit X J R t k d j C n
  let M := a * (∫ ω in E, amount X J R t n ω ∂P)
  let L := a * (∫ ω in E ∩ Uᶜ, amount X J R t (n+1) ω ∂P)
  have pa : 0 < a := by unfold a; positivity
  have pm : 0 ≤ M := mul_nonneg pa.le (integral_nonneg fun _ => charge_nonneg _ _ _)
  have ps := stepTime_pos n
  letI : IsFiniteMeasure (volume.restrict (timeSlab n)) := by unfold timeSlab; infer_instance
  obtain ⟨ih,ig,cost⟩ := input E me
  have mono : G ≤ᵐ[W] H := by
    have sub := stage_dec ht hr J n
    have onTime : ∀ᵐ p ∂W, p.1 ∈ timeSlab n :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (show MeasurableSet (timeSlab n) from measurableSet_Ioc))
    filter_upwards [onTime] with p hu
    have b := (stage_time ht hu).2.trans_lt (past_bounds ht _).2
    exact mul_le_mul_of_nonneg_left
      (heat_mono (X (sliceTime t n p.1).toNNReal p.2) (sub_pos.mpr b) sub) pa.le
  have av : (∫ p, H p ∂W) ≤ stepTime n * M := by
    dsimp only [W, H, A, averageSpace]
    rw [integral_prod _ ih]
    calc
      _ = ∫ _ in timeSlab n, M := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (timeSlab n) from measurableSet_Ioc)] with u hu
        change (∫ ω in E, a * heatAt X t A (sliceTime t n u) ω ∂P) = M
        rw [integral_const_mul,early_mean h.1 ht (stage_meas J R t n) me hu]
        rfl
      _ ≤ _ := by
        rw [setIntegral_const, smul_eq_mul, timeSlab, Real.volume_real_Ioc_of_le (by positivity),sub_zero]
        exact mul_le_mul_of_nonneg_right (by linarith) pm
  have lower : stepTime n / 2 * L ≤ ∫ p, capped H G (barrier d j C n) p ∂W := by
    dsimp only [W, H, G, A, A', averageSpace]
    rw [integral_prod _ ig]
    calc
      _ = ∫ _ in timeSlab n, L := by
        rw [setIntegral_const,smul_eq_mul,timeSlab,Real.volume_real_Ioc_of_le (by positivity),sub_zero]
      _ ≤ _ := by
        refine integral_mono_ae (integrable_const _) ig.integral_prod_left ?_
        filter_upwards [ae_restrict_mem (show MeasurableSet (timeSlab n) from measurableSet_Ioc)] with u hu
        exact early_minor h ht ne w me hu R k d j C
  have out := poles_to_contraction hd hj hc pm
    (show 0 ≤ᵐ[W] H from ae_of_all _ fun _ => mul_nonneg pa.le (charge_nonneg _ _ _))
    mono ih ig av lower cost
  apply (mul_le_mul_iff_right₀ pa).mp
  rw [mul_left_comm a]
  exact out

def StepConclusion (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (J : Set ℝ) (R t k d j C : ℝ) (n : ℕ) : Prop :=
  let G := F (pastTime t n).toNNReal
  let U := stageExit X J R t k d j C n
  let M := amount X J R t
  (P[U.indicator (fun _ => (1:ℝ)) | G] ≤ᵐ[P] fun w => M n w / level t k d j C n) ∧
  (P[Uᶜ.indicator (M (n+1)) | G] ≤ᵐ[P] fun w => 6*smallFee d*M n w) ∧
  P[endRead X t J | G] ≤ᵐ[P] M n

theorem interval_survival_step [F.IsComplete P] (h : ReadPaths P F X μ)
    (ht : 0 < t) (ne : J.Nonempty) (ord : J.OrdConnected) (w : shortWidth J t)
    (hr : 0 < R) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (input : SlabInput P F X J R t k d j C n) :
    StepConclusion P F X J R t k d j C n := by
  obtain ⟨f,z⟩ := first_third_stage h ht ne ord w hr hc k d j n
  have m (i) : Measurable[F (pastTime t i).toNNReal] (amount X J R t i) :=
    (pair_meas (sub_pos.mpr (past_bounds ht i).2) _).comp (h.1.ad _)
  have i (l) : Integrable (amount X J R t l) P :=
    h.1.current _ _ (past_bounds ht l).1 (past_bounds ht l).2 _ (stage_meas ..)
  have mc := F.le _ _ (exit_meas h ht ne w R k d j C n)
  refine ⟨f,past_le (F.le _) ((i (n+1)).indicator mc.compl)
    ((i n).const_mul _) (measurable_const.mul (m n)).stronglyMeasurable ?_,z⟩
  intro E me
  rw [setIntegral_indicator mc.compl,integral_const_mul]
  exact contraction_past h ht ne w hr hd hj hc input me

theorem step_parameters (hd : 0 < d) (hc : 0 < C) (j : ℝ) :
    0 < barrierStart d j C ∧ 0 < 6*smallFee d ∧ 6*smallFee d < (2:ℝ)^(-1/d) := by
  refine ⟨barrier_pos hc _ _,mul_pos (by norm_num) (smallFee_pos _),?_⟩
  rw [neg_div,one_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  change 6*smallFee d < (stepRatio d)⁻¹
  rw [← one_div,lt_div_iff₀' (zero_lt_one.trans (ratio_gt_one hd))]
  exact six_fee d

end SHEUnified.Group19
end

#check @SHEUnified.Group19.remTime
#print axioms SHEUnified.Group19.remTime
#check @SHEUnified.Group19.pastTime
#print axioms SHEUnified.Group19.pastTime
#check @SHEUnified.Group19.stageSet
#print axioms SHEUnified.Group19.stageSet
#check @SHEUnified.Group19.amount
#print axioms SHEUnified.Group19.amount
#check @SHEUnified.Group19.level
#print axioms SHEUnified.Group19.level
#check @SHEUnified.Group19.stageExit
#print axioms SHEUnified.Group19.stageExit
#check @SHEUnified.Group19.sliceTime
#print axioms SHEUnified.Group19.sliceTime
#check @SHEUnified.Group19.timeSlab
#print axioms SHEUnified.Group19.timeSlab
#check @SHEUnified.Group19.averageSpace
#print axioms SHEUnified.Group19.averageSpace
#check @SHEUnified.Group19.slabRead
#print axioms SHEUnified.Group19.slabRead
#check @SHEUnified.Group19.rem_pos
#print axioms SHEUnified.Group19.rem_pos
#check @SHEUnified.Group19.rem_le
#print axioms SHEUnified.Group19.rem_le
#check @SHEUnified.Group19.rem_succ
#print axioms SHEUnified.Group19.rem_succ
#check @SHEUnified.Group19.past_bounds
#print axioms SHEUnified.Group19.past_bounds
#check @SHEUnified.Group19.stage_time
#print axioms SHEUnified.Group19.stage_time
#check @SHEUnified.Group19.amount_eq
#print axioms SHEUnified.Group19.amount_eq
#check @SHEUnified.Group19.stage_meas
#print axioms SHEUnified.Group19.stage_meas
#check @SHEUnified.Group19.stage_fin
#print axioms SHEUnified.Group19.stage_fin
#check @SHEUnified.Group19.stage_sub
#print axioms SHEUnified.Group19.stage_sub
#check @SHEUnified.Group19.stage_dec
#print axioms SHEUnified.Group19.stage_dec
#check @SHEUnified.Group19.level_pos
#print axioms SHEUnified.Group19.level_pos
#check @SHEUnified.Group19.exit_meas
#print axioms SHEUnified.Group19.exit_meas
#check @SHEUnified.Group19.first_third_stage
#print axioms SHEUnified.Group19.first_third_stage
#check @SHEUnified.Group19.SlabInput
#print axioms SHEUnified.Group19.SlabInput
#check @SHEUnified.Group19.heat_mono
#print axioms SHEUnified.Group19.heat_mono
#check @SHEUnified.Group19.early_mean
#print axioms SHEUnified.Group19.early_mean
#check @SHEUnified.Group19.early_minor
#print axioms SHEUnified.Group19.early_minor
#check @SHEUnified.Group19.contraction_past
#print axioms SHEUnified.Group19.contraction_past
#check @SHEUnified.Group19.StepConclusion
#print axioms SHEUnified.Group19.StepConclusion
#check @SHEUnified.Group19.interval_survival_step
#print axioms SHEUnified.Group19.interval_survival_step
#check @SHEUnified.Group19.step_parameters
#print axioms SHEUnified.Group19.step_parameters

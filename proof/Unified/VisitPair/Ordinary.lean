import Unified.VisitPair.Kernel
import Unified.VisitPair.Physical

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Real
open scoped NNReal ENNReal
namespace Unified.VisitPair

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {z : ℝ}

def lap (P : Measure Ω) (Y : Paths.Process Ω) (s : ℝ≥0) (f : State → ℝ) :=
  ∫ ω, exp (-f (Y s ω)) ∂P

def inc (P : Measure Ω) (X Y : Paths.Process Ω) (s : ℝ≥0) (f : State → ℝ) :=
  lap P Y s f - lap P X s f

def damp (X Y : Paths.Process Ω) (s : ℝ≥0) (f : State → ℝ) (ω : Ω) :=
  gap (f (Y s ω)) (f (X s ω) - f (Y s ω))

theorem lap_int {U : Ω → State} {f : State → ℝ}
    (mu : Measurable U) (mf : Measurable f) (hf : ∀ μ, 0 ≤ f μ) :
    Integrable (fun ω => exp (-f (U ω))) P := by
  refine (integrable_const (1:ℝ)).mono'
    (Real.continuous_exp.measurable.comp (mf.comp mu).neg).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (hf _))

theorem inc_eq (p : Pair P F X Y z) (s : ℝ≥0) {f : State → ℝ}
    (mf : Measurable f) (hf : ∀ μ, 0 ≤ f μ) :
    inc P X Y s f = ∫ ω, damp X Y s f ω ∂P := by
  unfold inc lap
  rw [← integral_sub (lap_int ((p.ay s).mono (F.le s) le_rfl) mf hf)
    (lap_int ((p.ax s).mono (F.le s) le_rfl) mf hf)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [damp, gap_sub, show f (Y s ω) + (f (X s ω) - f (Y s ω)) = f (X s ω) by ring]

theorem damp_int (p : Pair P F X Y z) (s : ℝ≥0) {f : State → ℝ}
    (mf : Measurable f) (hf : ∀ μ, 0 ≤ f μ) :
    Integrable (damp X Y s f) P := by
  refine ((lap_int ((p.ay s).mono (F.le s) le_rfl) mf hf).sub
    (lap_int ((p.ax s).mono (F.le s) le_rfl) mf hf)).congr ?_
  filter_upwards with ω
  rw [Pi.sub_apply, damp, gap_sub, show f (Y s ω) + (f (X s ω) - f (Y s ω)) = f (X s ω) by ring]

theorem short_bound (p : Pair P F X Y z) (s : ℝ≥0)
    {f : State → ℝ} (mf : Measurable f) (hf : ∀ μ, 0 ≤ f μ)
    {L δ : ℝ} (h : 0 ≤ L*z+δ)
    (hs : inc P X Y s f ≤ lap P Y s f * (L*z+δ)) :
    inc P X Y s f ≤ L*z+δ := by
  have hi := lap_int (P:=P) ((p.ay s).mono (F.le s) le_rfl) mf hf
  have hle : lap P Y s f ≤ 1 := by
    simpa [lap] using integral_mono hi (integrable_const (1:ℝ))
      (fun ω => exp_le_one_iff.mpr (neg_nonpos.mpr (hf (Y s ω))))
  exact hs.trans (mul_le_of_le_one_left h hle)

def unit := ball 0 1
def cutTest (c : ℝ) (μ : State) := mass unit μ / c
def firstTest (H ε : ℝ) (μ : State) := mass unit μ + ε * heat H 0 μ
def firstEvent (X Y : Paths.Process Ω) (H U c : ℝ) :=
  {ω | heat H 0 (Y 1 ω) ≤ U ∧ c ≤ mass unit (X 1 ω)}
def firstObs (P : Measure Ω) (X Y : Paths.Process Ω) (H U c : ℝ) :=
  ∫ ω in firstEvent X Y H U c, Z X Y 1 unit ω ∂P

def wide (R : ℝ) := ball 0 R
def core (R : ℝ) := ball 0 (R/4)
def full (R ε η : ℝ) (μ : State) := mass (wide R) μ / η + ε * heat 2 0 μ
def halfTest (R ε η : ℝ) (μ : State) := full R ε η μ / 2
def localized (P : Measure Ω) (X Y : Paths.Process Ω) (s : ℝ≥0) (R ε η : ℝ) :=
  ∫ ω, gap (full R ε η (Y s ω)) (Z X Y s (core R) ω / η) ∂P
def secondEvent (Y : Paths.Process Ω) (s : ℝ≥0) (R U η : ℝ) :=
  {ω | mass (wide R) (Y s ω) ≤ U*η ∧ heat 2 0 (Y s ω) ≤ U}
def secondObs (P : Measure Ω) (X Y : Paths.Process Ω) (s : ℝ≥0) (R U η : ℝ) :=
  ∫ ω in secondEvent Y s R U η, Z X Y s (core R) ω ∂P

theorem unit_meas : MeasurableSet unit := measurableSet_Ioo
theorem wide_meas (R : ℝ) : MeasurableSet (wide R) := measurableSet_Ioo
theorem core_meas (R : ℝ) : MeasurableSet (core R) := measurableSet_Ioo

theorem first_obs (p : Pair P F X Y z) (hz : 0 ≤ z)
    {H A E L δ : ℝ} (hH : 0 < H) (k : FirstCut A E (heatKernel H 0) L)
    (lower : A*z ≤ inc P X Y 1 (firstTest H k.ε))
    (short : inc P X Y 1 (cutTest k.c) ≤ L*z+δ) :
    k.c*z - exp 1*k.c*δ ≤ firstObs P X Y H k.U k.c := by
  have hc := k.low
  have he := k.pos
  have ma : Measurable (firstTest H k.ε) :=
    (meas_mass unit_meas).add ((meas_heat H 0).const_mul _)
  have mb : Measurable (cutTest k.c) := (meas_mass unit_meas).div_const _
  have na (μ : State) : 0 ≤ firstTest H k.ε μ :=
    add_nonneg measureReal_nonneg (mul_nonneg he.le (HeatStart.nonneg _ _ _))
  have nb (μ : State) : 0 ≤ cutTest k.c μ := div_nonneg measureReal_nonneg hc.le
  let V := firstEvent X Y H k.U k.c
  have mv : MeasurableSet V := by
    have mx := (p.ax 1).mono (F.le 1) le_rfl
    have my := (p.ay 1).mono (F.le 1) le_rfl
    exact (measurableSet_le ((meas_heat H 0).comp my) measurable_const).inter
      (measurableSet_le measurable_const ((meas_mass unit_meas).comp mx))
  let b := k.ε*heatKernel H 0 + exp (-(k.ε*k.U))
  let q := exp 1*k.c
  have hq : 0 < q := mul_pos (exp_pos _) hc
  have iv := (p.intZ 1 unit_meas).indicator mv
  have im := (p.mart.integrable 1).const_mul b
  have iq := (damp_int p 1 mb nb).const_mul q
  have main : inc P X Y 1 (firstTest H k.ε) ≤
      firstObs P X Y H k.U k.c + b*z + q*inc P X Y 1 (cutTest k.c) := by
    rw [inc_eq p _ ma na, inc_eq p _ mb nb]
    unfold firstObs
    have ivm : Integrable (fun ω => V.indicator (Z X Y 1 unit) ω + b * M X Y 1 ω) P := iv.add im
    rw [← integral_indicator mv, ← p.mean 1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add iv im, ← integral_add ivm iq]
    refine integral_mono_ae (damp_int p 1 ma na) ((iv.add im).add iq) ?_
    filter_upwards [p.ord] with ω ho
    obtain ⟨h₁,h₂⟩ := diff_bounds (ho 1) unit
    obtain ⟨h₃,h₄⟩ := heat_bounds (ho 1) hH 0
    have g := first_gate (U:=k.U) (h:=heat H 0 (Y 1 ω)) (y:=mass unit (Y 1 ω))
      (show 0 ≤ mass unit (Y 1 ω) from measureReal_nonneg) h₁ h₂
      (HeatStart.nonneg (Y 1 ω) H 0) h₃ h₄ he hc
    change gap (firstTest H k.ε (Y 1 ω))
        (firstTest H k.ε (X 1 ω) - firstTest H k.ε (Y 1 ω)) ≤
      V.indicator (Z X Y 1 unit) ω + b*M X Y 1 ω + q*damp X Y 1 (cutTest k.c) ω
    have eq : firstTest H k.ε (X 1 ω) - firstTest H k.ε (Y 1 ω) =
        diff unit (X 1 ω) (Y 1 ω) + k.ε*(heat H 0 (X 1 ω) - heat H 0 (Y 1 ω)) := by
      unfold firstTest diff
      ring
    have eq' : cutTest k.c (X 1 ω) - cutTest k.c (Y 1 ω) =
        diff unit (X 1 ω) (Y 1 ω)/k.c := (sub_div _ _ _).symm
    rw [eq, damp, eq']
    have eu : mass unit (Y 1 ω) + diff unit (X 1 ω) (Y 1 ω) =
        mass unit (X 1 ω) := by unfold diff; ring
    rw [eu] at g
    by_cases hv : ω ∈ V
    · rw [indicator_of_mem hv]
      rw [ite_eq_left (show heat H 0 (Y 1 ω) ≤ k.U ∧ k.c ≤ mass unit (X 1 ω) from hv)] at g
      exact g
    · rw [indicator_of_notMem hv]
      rw [ite_eq_right (show ¬(heat H 0 (Y 1 ω) ≤ k.U ∧ k.c ≤ mass unit (X 1 ω)) from hv)] at g
      exact g
  have res : k.c + b + q*L ≤ A := k.reserve
  change k.c*z - q*δ ≤ _
  nlinarith only [lower, main, mul_le_mul_of_nonneg_right res hz,
    mul_le_mul_of_nonneg_left short hq.le]

theorem second_obs (p : Pair P F X Y z) (hz : 0 ≤ z) (s : ℝ≥0)
    {R ε η A L K δ e : ℝ} (hr : 8 ≤ R) (he : 0 < ε) (ht : 0 < η)
    (hk : 0 < K) (cut : 2 * exp (-K) * L ≤ A/2)
    (lower : A*z - e ≤ localized P X Y s R ε η)
    (short : inc P X Y s (halfTest R ε η) ≤ L*z + δ) :
    A/2*η*z - η*(e + 2*exp (-K)*δ) ≤ secondObs P X Y s R (2*K + 2*K/ε) η := by
  let V := secondEvent Y s R (2*K + 2*K/ε) η
  let q := 2*exp (-K)
  have hq : 0 < q := by unfold q; positivity
  have mv : MeasurableSet V := by
    have my := (p.ay s).mono (F.le s) le_rfl
    exact (measurableSet_le ((meas_mass (wide_meas R)).comp my) measurable_const).inter
      (measurableSet_le ((meas_heat 2 0).comp my) measurable_const)
  have mf : Measurable (halfTest R ε η) :=
    (((meas_mass (wide_meas R)).div_const η).add ((meas_heat 2 0).const_mul ε)).div_const _
  have nf (μ : State) : 0 ≤ halfTest R ε η μ :=
    div_nonneg (add_nonneg (div_nonneg measureReal_nonneg ht.le)
      (mul_nonneg he.le (HeatStart.nonneg _ _ _))) (by norm_num)
  have iv := (p.intZ s (core_meas R)).indicator mv
  have iq := (damp_int p s mf nf).const_mul q
  have sub : core R ⊆ wide R := by
    intro x hx
    change 0 - R/4 < x ∧ x < 0 + R/4 at hx
    change 0 - R < x ∧ x < 0 + R
    constructor <;> linarith [hx.1,hx.2]
  have main : localized P X Y s R ε η ≤
      η⁻¹ * secondObs P X Y s R (2*K + 2*K/ε) η + q*inc P X Y s (halfTest R ε η) := by
    rw [inc_eq p _ mf nf]
    unfold localized secondObs
    rw [← integral_indicator mv, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (iv.const_mul _) iq]
    refine integral_mono_of_nonneg ?_ ((iv.const_mul _).add iq) ?_
    · filter_upwards [p.ord] with ω ho
      exact gap_nonneg (div_nonneg (diff_bounds (ho s) _).1 ht.le)
    filter_upwards [p.ord] with ω ho
    have d : Z X Y s (core R) ω / η ≤ full R ε η (X s ω) - full R ε η (Y s ω) := by
      have k := div_le_div_of_nonneg_right (diff_mono (ho s) sub) ht.le
      have j := mul_nonneg he.le (heat_bounds (ho s) (show 0 < (2:ℝ) by norm_num) 0).1
      unfold full Z
      unfold diff at k ⊢
      simp only [sub_div] at k ⊢
      linarith
    have g := second_gate (K:=K) (h:=heat 2 0 (Y s ω)) (b:=mass (wide R) (Y s ω))
      (show 0 ≤ mass (wide R) (Y s ω) from measureReal_nonneg)
      (HeatStart.nonneg (Y s ω) 2 0) (diff_bounds (ho s) (core R)).1 d he ht hk
    change _ ≤ η⁻¹ * V.indicator (Z X Y s (core R)) ω + q*damp X Y s (halfTest R ε η) ω
    rw [← div_eq_inv_mul, damp]
    simp only [halfTest, ← sub_div]
    by_cases hv : ω ∈ V
    · rw [indicator_of_mem hv]
      rw [ite_eq_left (show mass (wide R) (Y s ω) ≤ (2*K+2*K/ε)*η ∧
        heat 2 0 (Y s ω) ≤ 2*K+2*K/ε from hv)] at g
      exact g
    · rw [indicator_of_notMem hv]
      rw [ite_eq_right (show ¬(mass (wide R) (Y s ω) ≤ (2*K+2*K/ε)*η ∧
        heat 2 0 (Y s ω) ≤ 2*K+2*K/ε) from hv)] at g
      exact g
  change q*L ≤ A/2 at cut
  have h : A/2*z - (e+q*δ) ≤ η⁻¹ * secondObs P X Y s R (2*K + 2*K/ε) η := by
    nlinarith only [main, lower, mul_le_mul_of_nonneg_right cut hz,
      mul_le_mul_of_nonneg_left short hq.le]
  rw [← div_eq_inv_mul] at h
  convert (le_div_iff₀ ht).mp h using 1
  unfold q
  ring

end Unified.VisitPair

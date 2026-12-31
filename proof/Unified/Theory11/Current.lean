import Unified.Theory11.Stages
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


/-- The same coordinate integrand on the whole original clock.
Subtract its value at the restart, so the cut atom is excluded. -/
def capped (P : Model D) (M : ℝ) (i : ↥D) (X : Ω → Path D) (z : Ω × Point) :=
  if 0 < z.2.1 ∧ z.2.2.1 ∈ Ico (cell P i) (cell P i + P.l) ∧ z.2.2.2 ∈ Ioc 0 M then
    amp P i (X z.1) z.2.1 * z.2.2.2 / P.l else 0

def coarse (P : Model D) (M : ℝ) (i : ↥D) (X : Ω → Path D) (z : Ω × Point) :=
  if 0 < z.2.1 ∧ large P M i z.2 then
    amp P i (X z.1) z.2.1 * z.2.2.2 / P.l else 0

def whole (P : Model D) (i : ↥D) (X : Ω → Path D) := coarse P 0 i X

omit m in
lemma whole_split (P : Model D) (hM : 0 < M) (i : ↥D) (X : Ω → Path D) :
    whole P i X = capped P M i X + coarse P M i X := by
  funext z
  simp only [whole,capped,coarse,large,mem_Ioc,Pi.add_apply]
  split_ifs <;> first | simp | grind
  all_goals grind

variable (h : Regular F a X)
include h

theorem coarse_pred (P : Model D) (M : ℝ) (i : ↥D) :
    MarkedPredictable F (coarse P M i X) := by
  obtain ⟨K,hK⟩ := P.lip
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hp := pre_predictable h.adapted h.paths
  unfold MarkedPredictable coarse large amp
  apply Measurable.ite
  · exact (((pred_time F).comp measurable_fst) (measurableSet_Ioi (a := 0))).inter
      ((measurable_snd.fst (measurableSet_Ico (a := cell P i) (b := cell P i+P.l))).inter (measurable_snd.snd (measurableSet_Ioi (a := M))))
  · exact ((measurable_const.mul (hK.continuous.measurable.comp ((measurable_pi_apply i).comp
      (hp.comp measurable_fst)))).mul measurable_snd.snd).div_const _
  · exact measurable_const

theorem capped_pred (P : Model D) (M : ℝ) (i : ↥D) :
    MarkedPredictable F (capped P M i X) := by
  obtain ⟨K,hK⟩ := P.lip
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hp := pre_predictable h.adapted h.paths
  unfold MarkedPredictable capped amp
  apply Measurable.ite
  · exact (((pred_time F).comp measurable_fst) (measurableSet_Ioi (a := 0))).inter
      ((measurable_snd.fst (measurableSet_Ico (a := cell P i) (b := cell P i+P.l))).inter (measurable_snd.snd (measurableSet_Ioc (a := 0) (b := M))))
  · exact ((measurable_const.mul (hK.continuous.measurable.comp ((measurable_pi_apply i).comp
      (hp.comp measurable_fst)))).mul measurable_snd.snd).div_const _
  · exact measurable_const

theorem capped_cost [F.IsRightContinuous] (P : Model D) (hM : 0 < M) (i : ↥D) :
    LocalCost α μ (capped P M i X) := by
  intro T
  have hh (k : ℕ) := exit_regular_square (α := α) (P := P) (T := T) (μ := μ) h hM k i
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  let K (k : ℕ) : Localization α μ F (stopped (fun ω => (exitTime X T k ω : WithTop ℝ≥0))
      (field P 0 T 0 M i X)) :=
    ⟨fun _ _ => ⊤,fun _ => ht,fun _ => stopped_memLp ht (hh k),
      fun _ => ae_of_all _ fun _ => ⟨0,le_top⟩⟩
  filter_upwards [ae_all_iff.mpr fun k => (K k).cost_finite T] with ω hw
  obtain ⟨k,_,he⟩ := exit_cover h ω T
  apply lt_of_eq_of_lt _ (hw k)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_fst measurable_const)] with p hp
  have ht' : p.1 ≤ T := hp
  by_cases hv : 0 < p.1
  · rw [stopped,indicator_of_mem (show (ω,p) ∈ untilSet (fun w => (exitTime X T k w : WithTop ℝ≥0)) from
        ⟨hv,WithTop.coe_le_coe.mpr (ht'.trans he.ge)⟩)]
    simp [capped,amp,field,noise,hv,ht']
  · simp [capped,stopped,untilSet,hv]


theorem coarse_sections (P : Model D) (hM : 0 < M) (i : ↥D) (α : Index)
    (ω : Ω) (T : ℝ≥0) :
    IntegrableOn (fun q => coarse P M i X (ω,q)) {q : Point | q.1 ≤ T} (intensity α) ∧
    (∫ q in {q : Point | q.1 ≤ T}, coarse P M i X (ω,q) ∂intensity α) =
      ∫ v in Ioc 0 T, compensation α M * amp P i (X ω) v ∂clock := by
  let f := (Ioc 0 T).indicator (amp P i (X ω))
  let g := (Ico (cell P i) (cell P i + P.l)).indicator (fun _ => (1 : ℝ))
  let k := (Ioi M).indicator (fun z => z)
  have he : {q : Point | q.1 ≤ T}.indicator (fun q => coarse P M i X (ω,q)) =
      fun q => (f q.1 * (g q.2.1 * k q.2.2)) / P.l := by
    funext q
    simp only [coarse,large,f,g,k,indicator,mem_ofPred_eq,mem_Ioc,mem_Ioi]
    split_ifs <;> simp only [mul_zero,zero_mul,one_mul,zero_div] <;> grind
  have hm : MeasurableSet {q : Point | q.1 ≤ T} := measurableSet_le measurable_fst measurable_const
  constructor
  · have hf : Integrable f clock := (amp_int (show (0:ℝ) < 1 from one_pos)
        (show (1:ℝ) < 2 by norm_num) i (adapted_pred h.adapted h.paths P 1 2 0 T i)
        (h.paths ω)).integrable_indicator measurableSet_Ioc
    have hg : Integrable g := (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
    have hk : Integrable k (marks α) := (large_first α hM).integrable_indicator measurableSet_Ioi
    rw [← integrable_indicator_iff hm,he]
    exact (hf.mul_prod (hg.mul_prod hk)).div_const _
  rw [← integral_indicator hm,he,integral_div,intensity,
    integral_prod_mul f (fun q : ℝ × ℝ => g q.1 * k q.2),integral_prod_mul g k,integral_const_mul]
  unfold f g k compensation
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ioi,setIntegral_const]
  simp only [smul_eq_mul,mul_one,Measure.real,Real.volume_Ico,add_sub_cancel_left,
    ENNReal.toReal_ofReal P.hl.le]
  change (∫ v in Ioc 0 T, amp P i (X ω) v ∂clock) * (P.l * _) / P.l = _
  field_simp [P.hl.ne']

omit [IsProbabilityMeasure μ] in
theorem coarse_local (P : Model D) (hM : 0 < M) (i : ↥D) : LocalOne α μ (coarse P M i X) :=
  fun T => ae_of_all μ fun ω => (coarse_sections h P hM i α ω T).1.hasFiniteIntegral



theorem whole_integral [F.IsComplete μ] [F.IsRightContinuous] (N : MarkedPRM α μ F)
    (P : Model D) (hM : 0 < M) (i : ↥D) :
    ∃ I J, Compensated N (whole P i X) I ∧ Adapted F I ∧
      (∀ ω, IsCadlag (fun t => I t ω)) ∧ Compensated N (capped P M i X) J ∧
      ∀ᵐ ω ∂μ, ∀ t, I t ω = J t ω + N.value (coarse P M i X) t ω := by
  have hp := capped_pred h P M i
  have hq := coarse_pred h P M i
  have hg := capped_cost (α := α) (μ := μ) h P hM i
  have hv := coarse_local (α := α) (μ := μ) h P hM i
  obtain ⟨J,hj,_⟩ := (N.exists_compensated_iff hp).mpr hg
  have hi := Unified.Stable.IsIntegral.add (g := capped P M i X) (f := coarse P M i X) hj.isIntegral
    ((N.canonical_iff _ _).mp (N.converges_one hq hv)) hg hv.localCost hp hq
  rw [whole_split P hM]
  obtain ⟨I,hI,ha,_,hc⟩ := (N.exists_compensated_iff (g := capped P M i X + coarse P M i X)
    (Measurable.add hp hq)).mpr (hg.add hv.localCost hp hq)
  exact ⟨I,J,hI,ha,hc,hj,hI.isIntegral.unique hi⟩


end Unified.Theory11

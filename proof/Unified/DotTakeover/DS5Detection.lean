import Unified.CoupleSeparation
import Unified.CoupleFiberObservation
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Detection and same-driver separation at the limit. The lower bound
    is for deterministic continuous tests of a compactified countable driver.
    The tests do not refer to the unknown conditional expectation. -/
noncomputable section
universe v
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified Unified.Couple Unified.Stable SheTheorem
namespace DS5.Detection
set_option maxHeartbeats 190000

abbrev Cell := Icc (-(π/2)) (π/2)
abbrev Cube (I : Type*) := I → Cell

def squash (x : ℝ) : Cell :=
  ⟨arctan x, (neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩

theorem squash_lip : LipschitzWith 1 squash := by
  have h : LipschitzWith 1 arctan := by
    apply lipschitzWith_of_nnNorm_deriv_le differentiable_arctan
    intro x
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm,Real.deriv_arctan,Real.norm_eq_abs,NNReal.coe_one,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (1+x^2))]
    exact div_le_self zero_le_one (by nlinarith [sq_nonneg x])
  exact fun x y => h x y

variable {I : Type*}
def encode (x : I → ℝ) : Cube I := fun i => squash (x i)
theorem encode_cont : Continuous (encode (I:=I)) :=
  continuous_pi fun i => squash_lip.continuous.comp (continuous_apply i)

theorem encode_emb [Countable I] : MeasurableEmbedding (encode (I:=I)) := by
  refine encode_cont.measurable.measurableEmbedding ?_
  intro x y he
  funext i
  exact arctan_injective (congrArg (fun z : Cube I => (z i : ℝ)) he)

variable {Ω : Type v} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : Ω → I → ℝ} {V : Ω → ℝ}

def TestGap (P : Measure Ω) (V : Ω → ℝ) (K : Ω → I → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ D : Cube I →ᵇ ℝ,
    c ≤ ∫ ω, |arctan (V ω) - D (encode (K ω))|^2 ∂P

/-- If the observation is noise-measurable up to completion, deterministic
    bounded continuous tests on the compact cube have arbitrarily small loss. -/
theorem small_loss [Countable I] (mk : Measurable K) (mv : Measurable V)
    {g : (I → ℝ) → ℝ} (mg : Measurable g)
    (he : arctan ∘ V =ᵐ[P] g ∘ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Cube I →ᵇ ℝ, (∫ ω, |arctan (V ω) - D (encode (K ω))|^2 ∂P) ≤ ε := by
  let T := encode ∘ K
  let f : Cube I → ℝ := Function.extend encode g (fun _ => 0)
  have mt : Measurable T := encode_emb.measurable.comp mk
  have mf : Measurable f := encode_emb.measurable_extend mg measurable_const
  have eq : arctan ∘ V =ᵐ[P] f ∘ T := by
    filter_upwards [he] with ω hw
    exact hw.trans ((encode_emb (I:=I)).injective.extend_apply g (fun _ => 0) (K ω)).symm
  have hi : MemLp f 2 (P.map T) :=
    (memLp_map_measure_iff mf.aestronglyMeasurable mt.aemeasurable).mpr
      ((atan_L2 (P:=P) mv).ae_eq eq)
  have hi' : MemLp f (ENNReal.ofReal 2) (P.map T) := by simpa using hi
  obtain ⟨D,hd,-⟩ := hi'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) hε
  simp only [Real.rpow_two] at hd
  rw [integral_map (f:=fun y => ‖f y - D y‖^2) mt.aemeasurable
    ((mf.sub D.continuous.measurable).norm.pow_const 2).aestronglyMeasurable] at hd
  refine ⟨D,le_trans (le_of_eq (integral_congr_ae ?_)) hd⟩
  filter_upwards [eq] with ω hw
  change arctan (V ω) = f (T ω) at hw
  rw [hw,Real.norm_eq_abs] <;> rfl

/-- Positivity is deduced by a contradiction argument in L². -/
theorem variance_of_testGap [Countable I] (hn : N ≤ m) (mk : Measurable K)
    (hle : MeasurableSpace.comap K inferInstance ≤ N)
    (hc : N ≤ augment P (MeasurableSpace.comap K inferInstance))
    (mv : Measurable V) (h : TestGap P V K) :
    0 < ∫ ω, condVar N (fun ω => arctan (V ω)) P ω ∂P := by
  let A := arctan ∘ V
  have ha : MemLp A 2 P := atan_L2 mv
  rw [condVar,integral_condExp hn]
  change 0 < ∫ ω, (A ω - P[A | N] ω)^2 ∂P
  by_contra! hle0
  have hzero := le_antisymm hle0 (integral_nonneg (fun ω => sq_nonneg _))
  have he := (zero_sq_iff ha (ha.condExp one_le_two)).mp hzero
  obtain ⟨g,mg,hg⟩ := factor_input hn hle hc
    (show Measurable[N] (P[A | N]) from stronglyMeasurable_condExp.measurable)
  obtain ⟨c,hc',hgap⟩ := h
  obtain ⟨D,hd⟩ := small_loss mk mv mg (he.trans hg) (half_pos hc')
  exact (not_lt_of_ge ((hgap D).trans hd)) (half_lt_self hc')

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F}
  {γ : ℝ} {μ : FiniteMeasure ℝ} {Z : Paths.Process Ω} {u : Paths.Field Ω}

def massTwo (Z : Paths.Process Ω) (ω : Ω) := ((Z 2 ω).mass : ℝ)

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Equality of completed fields. In particular, this does not condition
    only on a finite collection of marks, or only on compensated integrals. -/
theorem jump_input_eq (D : MarkedPRM a P F) :
    jumpInput D = augment P (MeasurableSpace.comap (jumpCode D) inferInstance) := by
  refine le_antisymm (jumpInput_le_augment D) ?_
  rintro S ⟨T,hT,he⟩
  have nul {A : Set Ω} (hA : P A = 0) : MeasurableSet[jumpInput D] A :=
    (show MeasurableSpace.generateFrom {s : Set Ω | P s = 0} ≤ jumpInput D from le_sup_right)
      A (MeasurableSpace.measurableSet_generateFrom hA)
  rw [← symmDiff_symmDiff_cancel_left T S]
  exact (jumpCode_le D T hT).symmDiff
    (nul (measure_symmDiff_eq_zero_iff.mpr he.symm))

theorem detect_white (h : Gaussian.Solution W γ μ Z u)
    (gap : TestGap P (massTwo Z) (whiteCode W)) : detected P (whiteInput W) Z := by
  have hm : Measurable (massTwo Z) :=
    Clock.measurable_mass.comp ((h.paths.adapted 2).mono (F.le 2) le_rfl)
  exact variance_of_testGap (whiteInput_le W) (measurable_whiteCode W) (whiteCode_le W)
    (whiteInput_le_augment W) hm gap

theorem detect_jump (h : LocalSolution D γ μ Z u)
    (gap : TestGap P (massTwo Z) (jumpCode D)) : detected P (jumpInput D) Z := by
  have hm : Measurable (massTwo Z) :=
    Clock.measurable_mass.comp ((h.paths.adapted 2).mono (F.le 2) le_rfl)
  exact variance_of_testGap (jumpInput_le D) (measurable_jumpCode D) (jumpCode_le D)
    (jumpInput_le_augment D) hm gap

/-- Core is explicit. For a completed standard Borel realization use core_completion. -/
theorem separate_white (core : Core P) (h : Gaussian.Solution W γ μ Z u)
    (gap : TestGap P (massTwo Z) (whiteCode W)) :
    WhiteSeparation.{v} γ μ ∧ ¬ Gaussian.PathwiseUnique.{v} γ μ := by
  have hs := white_variance core h (detect_white h gap)
  exact ⟨hs,hs.not_unique⟩

theorem separate_jump (core : Core P) (h : LocalSolution D γ μ Z u)
    (gap : TestGap P (massTwo Z) (jumpCode D)) :
    JumpSeparation.{v} a γ μ ∧ ¬ JumpPathwiseUnique.{v} a γ μ := by
  have hs := jump_variance core h (detect_jump h gap)
  exact ⟨hs,hs.not_unique⟩

#print axioms squash_lip
#print axioms encode_cont
#print axioms encode_emb
#print axioms small_loss
#print axioms variance_of_testGap
#print axioms jump_input_eq
#print axioms detect_white
#print axioms detect_jump
#print axioms separate_white
#print axioms separate_jump
end DS5.Detection

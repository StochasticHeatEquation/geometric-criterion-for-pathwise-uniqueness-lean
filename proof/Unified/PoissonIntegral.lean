import Unified.Poisson
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-! Compensated integrals of predictable blocks against the marked PRM.
The Hilbert-space domain concerns finite second moment integrands. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Stable

open scoped Nat
private def weight (r : ℝ≥0) (n : ℕ) := Real.exp (-r) * (r : ℝ) ^ n / (n)!

private theorem shift (r : ℝ≥0) (f : ℕ → ℝ) {b : ℝ}
    (hf : HasSum (fun n => weight r n * f (n+1)) b) :
    HasSum (fun n => weight r n * ((n : ℝ) * f n)) ((r : ℝ) * b) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert (hf.mul_left (r : ℝ)) using 1
  funext n
  unfold weight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
  field_simp

private theorem poisson_moment_of_sum (r : ℝ≥0) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {b : ℝ}
    (hs : HasSum (fun n => weight r n * f n) b) :
    Integrable f (poissonMeasure r) ∧ (∫ n, f n ∂poissonMeasure r) = b := by
  have hi : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf _)]
    exact hs.summable
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique hs⟩

theorem poisson_moments (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) ∧
    (∫ n, (n : ℝ) ∂poissonMeasure r) = r ∧
    (∫ n, (n : ℝ)^2 ∂poissonMeasure r) = (r : ℝ)^2 + r := by
  have h : HasSum (weight r) 1 := hasSum_one_poissonMeasure r
  have h1 : HasSum (fun n => weight r n * (n : ℝ)) (r : ℝ) := by
    simpa using shift r (fun _ => 1) (b := 1) (by simpa using h)
  have h2 : HasSum (fun n => weight r n * (n : ℝ)^2) ((r : ℝ)^2 + r) := by
    have h' := shift r (fun n => (n : ℝ)) (b := (r : ℝ) + 1) (by
      simpa [mul_add] using h1.add h)
    simpa [sq, mul_add] using h'
  have hi := poisson_moment_of_sum r (fun n => (n : ℝ)^2) (fun _ => sq_nonneg _) h2
  exact ⟨(memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr hi.1,
    (poisson_moment_of_sum r (fun n => (n : ℝ)) (fun n => by positivity) h1).2, hi.2⟩

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

namespace MarkedPRM
variable (D : MarkedPRM a P F)

theorem count_moments (A : Window a) :
    MemLp (fun ω => (D.count A ω : ℝ)) 2 P ∧
    (∫ ω, (D.count A ω : ℝ) ∂P) = (intensity a).real A.carrier ∧
    (∫ ω, (D.count A ω : ℝ)^2 ∂P) =
      ((intensity a).real A.carrier)^2 + (intensity a).real A.carrier := by
  have h := poisson_moments (intensity a A.carrier).toNNReal
  rw [← D.law A] at h
  have hm : AEMeasurable (D.count A) P := (D.measurable A).aemeasurable
  rw [integral_map hm (f := fun n => (n : ℝ)) Measurable.of_discrete.aestronglyMeasurable,
    integral_map hm (f := fun n => (n : ℝ)^2) Measurable.of_discrete.aestronglyMeasurable] at h
  exact ⟨h.1.comp_of_map hm, h.2⟩

theorem compensated_memLp (A : Window a) : MemLp (D.compensated A) 2 P :=
  (D.count_moments A).1.sub (memLp_const _)

theorem centered (A : Window a) : (∫ ω, D.compensated A ω ∂P) = 0 := by
  obtain ⟨h, he, _⟩ := D.count_moments A
  unfold compensated
  rw [integral_sub (h.integrable one_le_two) (integrable_const _), he]
  simp

theorem second (A : Window a) :
    (∫ ω, D.compensated A ω ^ 2 ∂P) = (intensity a).real A.carrier := by
  obtain ⟨h, he, hs⟩ := D.count_moments A
  let r := (intensity a).real A.carrier
  have hi := h.integrable one_le_two
  have h₂ := (hi.const_mul (2 * r))
  calc
    _ = ∫ ω, (D.count A ω : ℝ)^2 - 2 * r * D.count A ω + r^2 ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      unfold compensated r
      ring
    _ = _ := by
      have ha := integral_add (h.integrable_sq.sub h₂) (integrable_const (r^2))
      simp only [Pi.sub_apply] at ha
      rw [ha, integral_sub h.integrable_sq h₂, integral_const_mul, he, hs, integral_const]
      simp [r]
      ring

theorem future_meas {s : ℝ≥0} (A : Window a) (h : ∀ p ∈ A.carrier, s < p.1) :
    Measurable[futureCounts D.count s] (D.compensated A) := by
  have hc : Measurable[futureCounts D.count s] (D.count A) :=
    Measurable.of_comap_le (le_iSup (fun B : {B : Window a // ∀ p ∈ B.carrier, s < p.1} =>
      MeasurableSpace.comap (D.count B.val) inferInstance) ⟨A,h⟩)
  exact (show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real A.carrier) from .of_discrete).comp hc

theorem cond_centered {s : ℝ≥0} (A : Window a) (h : ∀ p ∈ A.carrier, s < p.1) :
    P[D.compensated A | F s] =ᵐ[P] 0 := by
  have hle : futureCounts D.count s ≤ m := iSup_le fun A => (D.measurable A.val).comap_le
  simpa only [D.centered, Pi.zero_def] using
    condExp_indep_eq hle (F.le s) (D.future_meas A h).stronglyMeasurable (D.future s).symm

theorem disjoint_cov (A B : Window a) (hd : Disjoint A.carrier B.carrier) :
    (∫ ω, D.compensated A ω * D.compensated B ω ∂P) = 0 := by
  have hi : IndepFun (D.count A) (D.count B) P := by
    have hp : Pairwise fun i j : Fin 2 =>
        Disjoint (![A,B] i).carrier (![A,B] j).carrier := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | exact hd | exact hd.symm | exact (h rfl).elim
    exact (D.disjoint 2 ![A,B] hp).indepFun (i := 0) (j := 1) (by decide)
  have hi' : IndepFun (D.compensated A) (D.compensated B) P :=
    hi.comp (show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real A.carrier)
      from .of_discrete) (show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real B.carrier)
      from .of_discrete)
  rw [hi'.integral_fun_mul_eq_mul_integral (D.compensated_memLp A).aestronglyMeasurable
    (D.compensated_memLp B).aestronglyMeasurable,
    D.centered, zero_mul]

theorem split (A B C : Window a) (hd : Disjoint B.carrier C.carrier)
    (he : A.carrier = B.carrier ∪ C.carrier) :
    D.compensated A =ᵐ[P] D.compensated B + D.compensated C := by
  filter_upwards [D.version A, D.version B, D.version C] with ω ha hb hc
  rw [he, measure_union hd C.measurable, hb, hc] at ha
  have h := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add (by simp) (by simp)] at h
  simp only [ENNReal.toReal_natCast] at h
  simp only [Pi.add_apply, compensated, he, measureReal_union hd C.measurable B.finite C.finite,
    ← h]
  ring

end MarkedPRM

def Window.take (A : Window a) (S : Set Point) (hS : MeasurableSet S) : Window a :=
  ⟨A.carrier ∩ S, A.measurable.inter hS,
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩

namespace MarkedPRM
variable (D : MarkedPRM a P F)

theorem cov_split (A B C E : Window a) (hd : Disjoint B.carrier C.carrier)
    (he : A.carrier = B.carrier ∪ C.carrier) :
    (∫ ω, D.compensated A ω * D.compensated E ω ∂P) =
      (∫ ω, D.compensated B ω * D.compensated E ω ∂P) +
      (∫ ω, D.compensated C ω * D.compensated E ω ∂P) := by
  have hi (U : Window a) : Integrable (fun ω => D.compensated U ω * D.compensated E ω) P :=
    (D.compensated_memLp U).integrable_mul (D.compensated_memLp E)
  rw [← integral_add (hi B) (hi C)]
  apply integral_congr_ae
  filter_upwards [D.split A B C hd he] with ω hω
  rw [hω, Pi.add_apply, add_mul]

theorem covariance (A B : Window a) :
    (∫ ω, D.compensated A ω * D.compensated B ω ∂P) =
      (intensity a).real (A.carrier ∩ B.carrier) := by
  let C := A.take B.carrier B.measurable
  let U := A.take B.carrierᶜ B.measurable.compl
  let V := B.take A.carrierᶜ A.measurable.compl
  have h₁ : Disjoint U.carrier B.carrier := by unfold U Window.take; simp; grind
  have h₂ : Disjoint V.carrier C.carrier := by unfold V C Window.take; simp; grind
  rw [D.cov_split A U C B (h₁.mono_right inter_subset_right)
    (by unfold U C Window.take; simp; grind), D.disjoint_cov U B h₁, zero_add]
  simp_rw [mul_comm (D.compensated C _) (D.compensated B _)]
  rw [D.cov_split B V C C h₂ (by unfold V C Window.take; simp; grind),
    D.disjoint_cov V C h₂, zero_add]
  simpa only [sq, C, Window.take] using D.second C

theorem weighted_covariance {s : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[F s] E)
    (A B : Window a) (hb : ∀ p ∈ B.carrier, s < p.1) :
    (∫ ω in E, D.compensated A ω * D.compensated B ω ∂P) =
      P.real E * (intensity a).real (A.carrier ∩ B.carrier) := by
  classical
  let S := {p : Point | s < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  let U := A.take Sᶜ hS.compl
  let V := A.take S hS
  have hu : ∀ p ∈ U.carrier, p.1 ≤ s := fun p hp => le_of_not_gt hp.2
  have hv : ∀ p ∈ V.carrier, s < p.1 := fun p hp => hp.2
  have he := F.le s E hE
  have hup : Measurable[F s] (D.compensated U) :=
    (show Measurable (fun n : ℕ => (n : ℝ) - (intensity a).real U.carrier)
      from .of_discrete).comp (D.past s U hu)
  have early : (∫ ω in E, D.compensated U ω * D.compensated B ω ∂P) = 0 := by
    have hi := D.compensated_indep (hup.indicator hE) B hb
    have hm := (D.compensated_memLp U).aestronglyMeasurable.indicator he
    have h := hi.integral_fun_mul_eq_mul_integral hm (D.compensated_memLp B).aestronglyMeasurable
    simp_rw [D.centered, mul_zero, ← indicator_mul_left, integral_indicator he] at h
    exact h
  have late : (∫ ω in E, D.compensated V ω * D.compensated B ω ∂P) =
      P.real E * (intensity a).real (A.carrier ∩ B.carrier) := by
    have hvb := (D.future_meas V hv).mul (D.future_meas B hb)
    have h1 : Measurable[F s] (E.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hE
    have hi : IndepFun (E.indicator (fun _ => (1 : ℝ)))
        (fun ω => D.compensated V ω * D.compensated B ω) P :=
      indep_of_indep_of_le (D.future s) h1.comap_le hvb.comap_le
    have h := hi.integral_fun_mul_eq_mul_integral (h1.mono (F.le s) le_rfl).aestronglyMeasurable
      ((D.compensated_memLp V).integrable_mul (D.compensated_memLp B)).aestronglyMeasurable
    have eq : V.carrier ∩ B.carrier = A.carrier ∩ B.carrier := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hb p h.2⟩, h.2⟩⟩
    simpa only [← indicator_mul_left E (fun _ => (1 : ℝ)) (fun ω => D.compensated V ω * D.compensated B ω), one_mul, integral_indicator he, setIntegral_const,
      smul_eq_mul, mul_one, D.covariance, eq] using h
  have hi (W : Window a) : IntegrableOn (fun ω => D.compensated W ω * D.compensated B ω) E P :=
    ((D.compensated_memLp W).integrable_mul (D.compensated_memLp B)).integrableOn
  rw [← late, ← zero_add (∫ ω in E, D.compensated V ω * D.compensated B ω ∂P), ← early,
    ← integral_add (hi U) (hi V)]
  apply integral_congr_ae
  have hs := D.split A U V (by unfold U V Window.take; simp; grind)
    (by unfold U V Window.take; simp; grind)
  filter_upwards [ae_restrict_of_ae hs] with ω hω
  rw [hω, Pi.add_apply, add_mul]

end MarkedPRM

/-- Indicator of an event known by the start, multiplied by an arbitrary
deterministic finite-intensity window strictly after that start. -/
structure Block (a : Index) (F : Filtration ℝ≥0 m) where
  start : ℝ≥0
  event : Set Ω
  known : MeasurableSet[F start] event
  cell : Window a
  after : ∀ p ∈ cell.carrier, start < p.1

namespace Block

variable (b c : Block a F) (D : MarkedPRM a P F)

theorem event_meas : MeasurableSet b.event := F.le b.start _ b.known

def increment : Ω → ℝ := b.event.indicator (D.compensated b.cell)

theorem increment_memLp : MemLp (b.increment D) 2 P :=
  (D.compensated_memLp b.cell).indicator b.event_meas.nullMeasurableSet

theorem increment_centered : (∫ ω, b.increment D ω ∂P) = 0 := by
  have h := D.compensated_indep
    (show Measurable[F b.start] (b.event.indicator (fun _ => (1 : ℝ)))
      from measurable_const.indicator b.known) b.cell b.after
  have hi := h.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator b.event_meas).aestronglyMeasurable
    (D.compensated_memLp b.cell).aestronglyMeasurable
  simpa only [increment, ← indicator_mul_left, one_mul, D.centered, mul_zero] using hi

theorem increment_covariance :
    (∫ ω, b.increment D ω * c.increment D ω ∂P) =
      P.real (b.event ∩ c.event) * (intensity a).real (b.cell.carrier ∩ c.cell.carrier) := by
  unfold increment
  simp_rw [← inter_indicator_mul, integral_indicator (b.event_meas.inter c.event_meas)]
  rcases le_total b.start c.start with h|h
  · exact D.weighted_covariance ((F.mono h _ b.known).inter c.known) b.cell c.cell c.after
  · simp_rw [mul_comm (D.compensated b.cell _) (D.compensated c.cell _),
      inter_comm b.cell.carrier]
    exact D.weighted_covariance (b.known.inter (F.mono h _ c.known)) c.cell b.cell b.after

variable (P) in
def fieldClass : Lp ℝ 2 (P.prod (intensity a)) :=
  indicatorConstLp 2 (b.event_meas.prod b.cell.measurable)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) b.cell.finite) 1

def incrementClass : Lp ℝ 2 P := (b.increment_memLp D).toLp (b.increment D)

theorem gram :
    ⟪b.incrementClass D, c.incrementClass D⟫ = ⟪b.fieldClass P, c.fieldClass P⟫ := by
  unfold fieldClass
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) b.cell.finite)
    (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) c.cell.finite), prod_inter_prod, measureReal_prod_prod,
    ← b.increment_covariance c D, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(b.increment_memLp D).coeFn_toLp, (c.increment_memLp D).coeFn_toLp] with ω hb hc
  simp only [incrementClass, hb, hc, Real.inner_apply]

end Block

section Gram
variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (x : ι → H) (y : ι → K) (hg : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫)

private def pairedSpan := Submodule.span ℝ (range fun i => (x i, y i))

include hg in
private theorem paired_norm {v : H × K} (hv : v ∈ pairedSpan x y) : ‖v.2‖ = ‖v.1‖ := by
  have he : ⟪v.2, v.2⟫ = ⟪v.1, v.1⟫ := by
    unfold pairedSpan at hv
    refine Submodule.span_induction₂
      (p := fun p q _ _ => ⟪p.2, q.2⟫ = ⟪p.1, q.1⟫)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv hv
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact hg i j
    · intros; simp
    · intros; simp
    · intro p q z _ _ _ hp hq; simp [inner_add_left, hp, hq]
    · intro p q z _ _ _ hq hz; simp [inner_add_right, hq, hz]
    · intro r p q _ _ h; simp [inner_smul_left, h]
    · intro r p q _ _ h; simp [inner_smul_right, h]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

include hg in
private theorem lift_gram :
    ∃ T : (Submodule.span ℝ (range x)) →ₗᵢ[ℝ] K,
      ∀ i, T ⟨x i, Submodule.subset_span (mem_range_self i)⟩ = y i := by
  have exist (v : Submodule.span ℝ (range x)) : ∃ w, (v.val, w) ∈ pairedSpan x y := by
    obtain ⟨v, hv⟩ := v
    change ∃ w, (v, w) ∈ pairedSpan x y
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ⟨y i, Submodule.subset_span (mem_range_self i)⟩
    | zero => exact ⟨0, (pairedSpan x y).zero_mem⟩
    | add _ _ _ _ h g =>
      obtain ⟨w,hw⟩ := h
      obtain ⟨z,hz⟩ := g
      exact ⟨w + z, (pairedSpan x y).add_mem hw hz⟩
    | smul r _ _ h =>
      obtain ⟨w,hw⟩ := h
      exact ⟨r • w, (pairedSpan x y).smul_mem r hw⟩
  choose T hT using exist
  have unique (v : Submodule.span ℝ (range x)) (w : K)
      (hw : (v.val,w) ∈ pairedSpan x y) : T v = w := by
    have h := paired_norm x y hg ((pairedSpan x y).sub_mem (hT v) hw)
    change ‖T v - w‖ = ‖v.val - v.val‖ at h
    simpa [sub_eq_zero] using h
  let L : (Submodule.span ℝ (range x)) →ₗᵢ[ℝ] K :=
    { toFun := T
      map_add' := fun u v => unique _ _ ((pairedSpan x y).add_mem (hT u) (hT v))
      map_smul' := fun r u => unique _ _ ((pairedSpan x y).smul_mem r (hT u))
      norm_map' := fun u => paired_norm x y hg (hT u) }
  exact ⟨L, fun i => unique _ _ (Submodule.subset_span (mem_range_self i))⟩

end Gram

/-- Elementary predictable fields over the marked spacetime intensity.
This subspace depends on the filtration, independently of a realization of N. -/
def elementary (a : Index) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    Submodule ℝ (Lp ℝ 2 (P.prod (intensity a))) :=
  Submodule.span ℝ (range fun b : Block a F => b.fieldClass P)

def Block.element (b : Block a F) (P : Measure Ω) [IsProbabilityMeasure P] :
    elementary a P F := ⟨b.fieldClass P, Submodule.subset_span (mem_range_self b)⟩

def Block.inClosure (b : Block a F) (P : Measure Ω) [IsProbabilityMeasure P] :
    (elementary a P F).topologicalClosure :=
  Submodule.inclusion (elementary a P F).le_topologicalClosure (b.element P)

namespace MarkedPRM
variable (D : MarkedPRM a P F)

private theorem extension_data :
    ∃ T : elementary a P F →ₗᵢ[ℝ] Lp ℝ 2 P, ∀ b : Block a F, T (b.element P) = b.incrementClass D :=
  lift_gram (fun b : Block a F => b.fieldClass P) (fun b => b.incrementClass D)
    (fun b c => b.gram c D)

def simpleIntegral : elementary a P F →ₗᵢ[ℝ] Lp ℝ 2 P := D.extension_data.choose

@[simp] theorem simpleIntegral_element (b : Block a F) :
    D.simpleIntegral (b.element P) = b.incrementClass D :=
  D.extension_data.choose_spec b

private theorem dense {a : Index} :
    DenseRange (Submodule.inclusion (elementary a P F).le_topologicalClosure) :=
  (denseRange_inclusion_iff subset_closure).2 subset_rfl

/-- The compensated integral as a linear isometry on the mean-square
closure of predictable blocks. No untruncated second moment is asserted. -/
def integralL2 : (elementary a P F).topologicalClosure →ₗᵢ[ℝ] Lp ℝ 2 P :=
  D.simpleIntegral.toLinearMap.extendOfIsometry
    (e := Submodule.inclusion (elementary a P F).le_topologicalClosure)
    dense (fun f => D.simpleIntegral.norm_map f)

theorem integralL2_simple (f : elementary a P F) :
    D.integralL2 (Submodule.inclusion (elementary a P F).le_topologicalClosure f) =
      D.simpleIntegral f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

@[simp] theorem integralL2_block (b : Block a F) :
    D.integralL2 (b.inClosure P) = b.incrementClass D :=
  (D.integralL2_simple (b.element P)).trans (D.simpleIntegral_element b)

theorem integralL2_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (b : ι → Block a F) :
    D.integralL2 (∑ i ∈ s, c i • (b i).inClosure P) =
      ∑ i ∈ s, c i • (b i).incrementClass D := by
  simp [map_sum]

theorem integralL2_isometry (f : (elementary a P F).topologicalClosure) :
    (∫ ω, D.integralL2 f ω ^ 2 ∂P) =
      ∫ p, f.val p ^ 2 ∂P.prod (intensity a) := by
  have h := congrArg (fun r : ℝ => r ^ 2) (D.integralL2.norm_map f)
  change ‖D.integralL2 f‖ ^ 2 = ‖f.val‖ ^ 2 at h
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h
  simpa only [L2.inner_def, Real.inner_apply, sq] using h

theorem integralL2_centered (f : (elementary a P F).topologicalClosure) :
    (∫ ω, D.integralL2 f ω ∂P) = 0 := by
  let one : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) 1
  have he (g : Lp ℝ 2 P) : ⟪one, g⟫ = ∫ ω, g ω ∂P := by
    simpa only [setIntegral_univ] using
      L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P _) g
  rw [← he]
  refine dense.induction_on (p := fun v => ⟪one, D.integralL2 v⟫ = 0) f
    (isClosed_eq (continuous_const.inner D.integralL2.continuous) continuous_const) ?_
  rintro ⟨v,hv⟩
  rw [D.integralL2_simple]
  unfold elementary at hv
  refine Submodule.span_induction
    (p := fun w hw => ⟪one, D.simpleIntegral ⟨w,hw⟩⟫ = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨b,rfl⟩
    change ⟪one, D.simpleIntegral (b.element P)⟫ = 0
    rw [D.simpleIntegral_element, he, ← b.increment_centered D]
    exact integral_congr_ae (b.increment_memLp D).coeFn_toLp
  · change ⟪one, D.simpleIntegral 0⟫ = 0
    simp
  · intro x y hx hy h k
    change ⟪one, D.simpleIntegral (⟨x,hx⟩ + ⟨y,hy⟩)⟫ = 0
    rw [map_add, inner_add_right, h, k, add_zero]
  · intro r x hx h
    change ⟪one, D.simpleIntegral (r • ⟨x,hx⟩)⟫ = 0
    rw [map_smul, inner_smul_right, h, mul_zero]

end MarkedPRM
end Unified.Stable
#print axioms Unified.Stable.MarkedPRM.integralL2_isometry
#print axioms Unified.Stable.MarkedPRM.integralL2_centered
#print axioms Unified.Stable.MarkedPRM.cond_centered

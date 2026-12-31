import SHEUnified.K2.MarkedSecondNorm

/-! Marked-clock on the original strips. Disjoint union lets marked_clock
operate on a common space without any coupling assumption between levels. -/
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace

variable {a γ t : ℝ} {δ : Index} {C : ℝ≥0∞}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}

theorem level_embedding (n : ℕ) : MeasurableEmbedding (@Sigma.mk ℕ Ωn n) := by
  have inj : Function.Injective (@Sigma.mk ℕ Ωn n) := by
    intro x y h
    simpa using h
  refine ⟨inj,?_,?_⟩
  · intro s hs
    rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf] at hs
    exact hs n
  intro s hs
  rw [Sigma.instMeasurableSpace,MeasurableSpace.measurableSet_iInf]
  intro i
  change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk n '' s))
  by_cases hi : i = n
  · subst i
    rwa [Set.preimage_image_eq _ inj]
  · have he : Sigma.mk i ⁻¹' (Sigma.mk n '' s) = (∅ : Set (Ωn i)) := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨y,_,hy⟩
      exact hi (congrArg Sigma.fst hy).symm
    rw [he]
    exact MeasurableSet.empty

def packed (u : ∀ n, Paths.Field (Ωn n)) : Density (Sigma Ωn) :=
  fun n ω z => Function.extend (Prod.map (Sigma.mk n) (id : Plane → Plane))
    (fun p : Ωn n × Plane => u n p.2.1.toNNReal p.1 p.2.2) (fun _ => 0) (ω,z)

omit mn in
theorem packed_eval (u : ∀ n, Paths.Field (Ωn n)) (n : ℕ) (ω : Ωn n) (z : Plane) :
    packed u n ⟨n,ω⟩ z = u n z.1.toNNReal ω z.2 := by
  have hinj : Function.Injective (@Sigma.mk ℕ Ωn n) := by
    intro x y h
    simpa using h
  exact (hinj.prodMap Function.injective_id).extend_apply _ _ (ω,z)

theorem packed_meas (u : ∀ n, Paths.Field (Ωn n)) (n : ℕ)
    (hp : Paths.PredictableField (Fn n).predictable (u n)) :
    Measurable (Function.uncurry (packed u n)) := by
  refine ((level_embedding (Ωn:=Ωn) n).prodMap
    (MeasurableEmbedding.id (α:=Plane))).measurable_extend
      (g:=fun p : Ωn n × Plane => u n p.2.1.toNNReal p.1 p.2.2) (g':=fun _ => 0) ?_ ?_
  · exact (predictable_measurable (Fn n) hp).comp
      (show Measurable (fun p : Ωn n × Plane => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  · exact measurable_const

def levelLaw (Pn : ∀ n, Measure (Ωn n)) (n : ℕ) : Measure (Sigma Ωn) :=
  (Pn n).map (Sigma.mk n)

theorem level_prob (n : ℕ) : IsProbabilityMeasure (levelLaw Pn n) :=
  (Measure.isProbabilityMeasure_map_iff (level_embedding n).measurable.aemeasurable).mpr
    inferInstance

omit [∀ n, IsProbabilityMeasure (Pn n)] in
theorem level_integral (n : ℕ) (f : Sigma Ωn → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂levelLaw Pn n) = ∫⁻ ω, f ⟨n,ω⟩ ∂Pn n :=
  (level_embedding n).lintegral_map f

omit mn in
theorem packed_value (u : ∀ n, Paths.Field (Ωn n)) (n : ℕ) (ω : Ωn n) (z : Plane) :
    values (packed u) n ⟨n,ω⟩ z = V (u n) ω z := by
  simp [values,packed_eval,V,value,slices]

omit mn in
theorem packed_mark (u : ∀ n, Paths.Field (Ωn n)) (b : Scheme a) (γ : ℝ)
    (n : ℕ) (ω : Ωn n) (z : Plane) :
    Conditional.marks b γ (packed u) n ⟨n,ω⟩ z = coef b γ n (u n) ω z := by
  rw [Conditional.marks,packed_eval]
  rfl

/-- Both expectations in the paper, with independently indexed sample spaces. -/
def StripClock (Pn : ∀ n, Measure (Ωn n)) (t : ℝ) (b : Scheme a) (γ : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  uniform (fun n => ∫⁻ ω, mass (box t) (V (u n)) ω + normP (box t) 2 (V (u n)) ω +
    normP (box t) a (coef b γ n (u n)) ω ∂Pn n) < ∞ ∧
  Tendsto (fun A => uniform (fun n => ∫⁻ ω,
    mass ((box t).restrict (outside A)) (V (u n)) ω +
    normP ((box t).restrict (outside A)) a (coef b γ n (u n)) ω ∂Pn n)) atTop (𝓝 0)

variable (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n))

def FieldSecond (Pn : ∀ n, Measure (Ωn n)) (t : ℝ) (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  ∀ n, 2 ≤ n → (∫⁻ ω, (normP (box t) 2 (V (u n)) ω)^2 ∂Pn n) < ∞

def FieldMean (Pn : ∀ n, Measure (Ωn n)) (μ : FiniteMeasure ℝ) (t : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  ∀ n, 2 ≤ n → ∀ᵐ z ∂box t, (∫⁻ ω, V (u n) ω z ∂Pn n) =
    Conditional.heat μ (z.1 + 1 / (n:ℝ)) z.2

omit [∀ n, IsProbabilityMeasure (Pn n)] in
theorem empty_clock (ha : 0 < a) : StripClock Pn 0 b γ u := by
  simp [StripClock,uniform,box,normP,mass,ha]

include h in
theorem clock_of_estimates (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u)
    (second :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-a*γ)/a) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(a*γ-1)/a)) :
    StripClock Pn t b γ u := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact empty_clock b u (zero_lt_one.trans h.lower)
  let : ∀ n, IsProbabilityMeasure (levelLaw Pn n) := fun n => level_prob n
  have hf : FiniteSecond (levelLaw Pn) t (values (packed u)) := by
    simpa only [FiniteSecond,level_integral,normP,packed_value,FieldSecond] using finite
  have hm : HeatMean (levelLaw Pn) μ t (values (packed u)) := by
    simpa only [HeatMean,level_integral,packed_value,FieldMean] using mean
  have hs : SecondEstimate (levelLaw Pn) (box t) a γ (values (packed u))
      (Conditional.marks b γ (packed u)) := by
    simpa only [SecondEstimate,uniform,level_integral,normP,mass,packed_value,packed_mark] using second
  have hc := SHEClosed.Conditional.marked_clock (levelLaw Pn) μ ht h.lower h.upper
    h.power h.sub b (packed u) (fun n hn => packed_meas u n (hp n hn)) hf hm (fun _ _ => hs)
  simpa only [ClockBounds,StripClock,uniform,level_integral,normP,mass,packed_value,packed_mark] using hc

/-- Direct common-space interface, including the zero strip. -/
theorem clock_common {Ω : Type*} [m : MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {F : ℕ → Filtration ℝ≥0 m} [∀ n, (F n).IsComplete (P n)] [∀ n, (F n).IsRightContinuous]
    (D : ∀ n, 2 ≤ n → MarkedPRM δ (P n) (F n)) (L : ∀ n, 2 ≤ n → Layer δ n)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ) (u : ℕ → Paths.Field Ω)
    {t : ℝ} (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (F n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂P n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) N)
    (finite : FiniteSecond P t (values (fromPaths u)))
    (mean : HeatMean P μ t (values (fromPaths u))) :
    ClockBounds P (box t) a (values (fromPaths u)) (Conditional.marks b γ (fromPaths u)) outside := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    have ha := zero_lt_one.trans h.lower
    simp [ClockBounds,uniform,box,normP,mass,ha]
  exact SHEClosed.Conditional.marked_clock P μ ht h.lower h.upper h.power h.sub b (fromPaths u)
    (fromPaths_measurable u (fun n hn => predictable_measurable (F n) (hp n hn))) finite mean
    (marked_second_norm_conditional D L μ b h u ht.le hc hl hp hv hs)

section Selected
variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
  (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
  (L : ∀ n, 2 ≤ n → Layer δ n)

include h in
/-- Any layer with a common finite scale constant. -/
theorem clock_selected {t : ℝ} (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      MildOn (D n hn) (L n hn) μ b (by omega) γ (u n) N)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u :=
  clock_of_estimates μ b h u ht hp finite mean
    (marked_second_norm D L μ b h u ht hc hl hp hv hs)

include h in
theorem clock_stage (ht : 0 ≤ t) (hc : C ≠ ∞)
    (hl : ∀ n (hn : 2 ≤ n), ScaleBound δ (weight (L n hn)) a C)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n), StageMild (Pn n) μ n (Driven.observed (D n hn) (L n hn))
      (Limit.select (L n hn) (intensity δ)) b γ (u n))
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u := by
  refine clock_selected μ b h u D L ht hc hl hp hv ?_ finite mean
  intro n hn N _
  exact mild_of_stage (D n hn) (L n hn) μ b (by omega) h (hp n hn) (hv n hn) (hs n hn)

/-- Stable restriction to [1/n,n]. -/
theorem clock_truncated (b : Scheme δ.val) (h : Admissible δ.val γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      FiniteOn (Pn n) (Driven.observed (D n hn) (truncated δ (by omega : 0 < n)))
        ((intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(n:ℝ)) (n:ℝ)))
        μ b (by omega : 0 < n) γ (u n) N)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u :=
  clock_of_estimates μ b h u ht hp finite mean
    (marked_truncated D μ b h u ht hp hv hs)

/-- Atomic marks obtained by selection at rate 2n². -/
theorem clock_atomic (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      FiniteOn (Pn n) (Driven.observed (D n hn) (atomic δ (by omega : 0 < n)))
        (((volume : Measure ℝ).comap NNReal.toReal).prod
          (volume.prod (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ)))))
        μ b (by omega : 0 < n) γ (u n) N)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u :=
  clock_of_estimates μ b h u ht hp finite mean
    (marked_atomic D μ b h u ht hp hv hs)

end Selected

/-- Direct Poisson counts. This branch uses neither a full stable process
nor the selected layer representation. -/
theorem clock_native {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
      AtomicOn (Pn n) μ b (by omega : 0 < n) γ (u n) N)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u :=
  clock_of_estimates μ b h u ht hp finite mean
    -- The fixed input has an unused implicit k. Its quantified level remains n.
    (marked_native (k:=2) μ b h u ht hp hv hs)

/-- Individual bounds and limits follow from the joint assertions by positivity. -/
def SeparateClock (Pn : ∀ n, Measure (Ωn n)) (t : ℝ) (b : Scheme a) (γ : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  uniform (fun n => ∫⁻ ω, mass (box t) (V (u n)) ω ∂Pn n) < ∞ ∧
  uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
  uniform (fun n => ∫⁻ ω, normP (box t) a (coef b γ n (u n)) ω ∂Pn n) < ∞ ∧
  Tendsto (fun A => uniform (fun n =>
    ∫⁻ ω, mass ((box t).restrict (outside A)) (V (u n)) ω ∂Pn n)) atTop (𝓝 0) ∧
  Tendsto (fun A => uniform (fun n =>
    ∫⁻ ω, normP ((box t).restrict (outside A)) a (coef b γ n (u n)) ω ∂Pn n)) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (Pn n)] in
theorem separate_clock (hc : StripClock Pn t b γ u) : SeparateClock Pn t b γ u := by
  refine ⟨lt_of_le_of_lt ?_ hc.1, lt_of_le_of_lt ?_ hc.1, lt_of_le_of_lt ?_ hc.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc.2 (fun _ => bot_le) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc.2 (fun _ => bot_le) ?_⟩
  · exact iSup_mono fun n => iSup_mono fun _ => lintegral_mono fun _ => le_self_add.trans le_self_add
  · exact iSup_mono fun n => iSup_mono fun _ => lintegral_mono fun _ => le_add_self.trans le_self_add
  · exact iSup_mono fun n => iSup_mono fun _ => lintegral_mono fun _ => le_add_self
  · exact fun _ => iSup_mono fun n => iSup_mono fun _ => lintegral_mono fun _ => le_self_add
  · exact fun _ => iSup_mono fun n => iSup_mono fun _ => lintegral_mono fun _ => le_add_self

section Direct
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k T : ℕ} {ν : Measure Plane} [SFinite ν] {F : Filtration ℝ≥0 m}
  {v : Paths.Field Ω}

/-- Elementary compensated sums driven by the *same* count measure N.
Disjoint cells are processed in time order. The next count is independent
of both the sum so far and the next predictable multiplier. -/
inductive SimpleCount (P : Measure Ω) (ν : Measure Plane) (T k : ℕ) (N : Set Plane → Ω → ℕ) :
    Lp (H T) 2 (P.prod ν) → Lp (H T) 2 P → Prop where
  | zero : SimpleCount P ν T k N 0 0
  | add {G J : Lp (H T) 2 (P.prod ν)} {U Z B : Lp (H T) 2 P} {S : Set Plane}
      (prev : SimpleCount P ν T k N G U) (ms : MeasurableSet S) (fs : ν S ≠ ∞)
      (free : ∀ᵐ p ∂P.prod ν, p.2 ∈ S → G p = 0)
      (input : ∀ᵐ p ∂P.prod ν, J p = S.indicator (fun _ => B p.1) p.2 + G p)
      (ind : IndepFun (fun ω => (U ω,B ω)) (N S) P)
      (meas : Measurable (N S)) {r : ℝ≥0} (rate : (r:ℝ) = 2 * (k:ℝ)^2 * (ν S).toReal)
      (law : P.map (N S) = poissonMeasure r)
      (output : ∀ᵐ ω ∂P, Z ω = (((N S ω:ℝ) - r) / k) • B ω) :
      SimpleCount P ν T k N J (U+Z)

omit [IsProbabilityMeasure P] in
theorem simple_energy {G J : Lp (H T) 2 (P.prod ν)} {B : Lp (H T) 2 P}
    {S : Set Plane} (ms : MeasurableSet S) (fs : ν S ≠ ∞)
    (free : ∀ᵐ p ∂P.prod ν, p.2 ∈ S → G p = 0)
    (input : ∀ᵐ p ∂P.prod ν, J p = S.indicator (fun _ => B p.1) p.2 + G p) :
    ‖J‖^2 = ‖G‖^2 + (ν S).toReal * ‖B‖^2 := by
  have he : ‖J‖ₑ^2 = ‖G‖ₑ^2 + ν S * ‖B‖ₑ^2 := by
    rw [sq_Lp,sq_Lp,sq_Lp]
    have hmeas : Measurable (fun p : Ω × Plane => S.indicator (fun _ => ‖B p.1‖ₑ^2) p.2) := by
      exact (((Lp.stronglyMeasurable B).measurable.comp measurable_fst).eNorm.pow_const
        (2:ℕ)).indicator (measurable_snd ms)
    have hb : (∫⁻ p : Ω × Plane, S.indicator (fun _ => ‖B p.1‖ₑ^2) p.2 ∂P.prod ν) =
        ν S * ∫⁻ ω, ‖B ω‖ₑ^2 ∂P := by
      rw [lintegral_prod _ hmeas.aemeasurable,← lintegral_const_mul' _ _ fs]
      apply lintegral_congr
      intro ω
      dsimp only
      rw [lintegral_indicator ms,setLIntegral_const,mul_comm]
    rw [← hb,← lintegral_add_right _ hmeas]
    apply lintegral_congr_ae
    filter_upwards [input,free] with p h1 h2
    by_cases hp : p.2 ∈ S
    · simp [h1,hp,h2 hp]
    · simp [h1,hp]
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (by finiteness) (ENNReal.mul_ne_top fs (by finiteness)),
    ENNReal.toReal_mul] at hr
  simpa using hr

omit [IsProbabilityMeasure P] in
theorem simple_count_sum {G : Lp (H T) 2 (P.prod ν)} {U : Lp (H T) 2 P}
    {N : Set Plane → Ω → ℕ} (hk : 0 < k) (hs : SimpleCount P ν T k N G U) :
    CountSum P T k U (‖G‖^2) := by
  induction hs with
  | zero => simpa using (CountSum.zero (P:=P) (T:=T) (k:=k))
  | @add G J U Z B S _ ms fs free input ind meas r rate law output ih =>
    have hc := CountSum.add ih output ind meas law
    rw [simple_energy ms fs free input]
    rwa [show (r:ℝ)/(2*(k:ℝ)^2) = (ν S).toReal by rw [rate]; field_simp] at hc

omit [IsProbabilityMeasure P] in
/-- A deterministic shift tests centering in the limit. Only convergence in
probability of the integrals is needed, even for the unshifted moment. -/
theorem shifted_fatou {Z : ℕ → Lp (H T) 2 P} {M : Ω → H T} {c : ℝ}
    (hy : TendstoInMeasure P (fun j ω => Z j ω) atTop M)
    (W : Lp (H T) 2 P) (hc : Tendsto (fun j => ‖W + Z j‖^2) atTop (𝓝 c)) :
    (∫⁻ ω, ‖W ω + M ω‖ₑ^2 ∂P) ≤ ENNReal.ofReal c := by
  obtain ⟨i,hi,hm⟩ := hy.exists_seq_tendsto_ae
  let f := fun j ω => ‖W ω + Z (i j) ω‖ₑ^2
  have hf (j) : Measurable (f j) :=
    ((Lp.stronglyMeasurable W).measurable.add
      (Lp.stronglyMeasurable (Z (i j))).measurable).eNorm.pow_const (2:ℕ)
  have ht : Tendsto (fun j => ∫⁻ ω, f j ω ∂P) atTop (𝓝 (ENNReal.ofReal c)) := by
    refine (ENNReal.tendsto_ofReal (hc.comp hi.tendsto_atTop)).congr fun j => ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,sq_Lp]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_add W (Z (i j))] with ω hw
    rw [hw]
    rfl
  rw [← ht.liminf_eq]
  refine le_trans ?_ (lintegral_liminf_le hf)
  apply lintegral_mono_ae
  filter_upwards [hm] with ω hw
  have hsq := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x:=W ω)).add hw).norm.pow 2)
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at hsq
  exact hsq.liminf_eq.ge

theorem probability_limit {Z : ℕ → Lp (H T) 2 P} {M : Ω → H T} {c : ℝ}
    (hy : TendstoInMeasure P (fun j ω => Z j ω) atTop M)
    (hm : AEStronglyMeasurable M P) (hc : Tendsto (fun j => ‖Z j‖^2) atTop (𝓝 c))
    (hz : ∀ j, ∀ w : H T, ⟪Lp.const 2 P w,Z j⟫ = 0) :
    ∃ Y : Lp (H T) 2 P, (Y : Ω → H T) =ᵐ[P] M ∧
      (∀ w : H T, ⟪Lp.const 2 P w,Y⟫ = 0) ∧ ‖Y‖ₑ^2 ≤ ENNReal.ofReal c := by
  have hb : (∫⁻ ω, ‖M ω‖ₑ^2 ∂P) ≤ ENNReal.ofReal c := by
    simpa using shifted_fatou hy 0 (by simpa using hc)
  have hl : MemLp M 2 P := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    norm_num
    exact hb.trans_lt ENNReal.ofReal_lt_top
  let Y := hl.toLp M
  have he : (Y : Ω → H T) =ᵐ[P] M := hl.coeFn_toLp
  have same (W : Lp (H T) 2 P) : ‖W+Y‖ₑ^2 = ∫⁻ ω, ‖W ω + M ω‖ₑ^2 ∂P := by
    rw [sq_Lp]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_add W Y, he] with ω h1 h2
    rw [h1,Pi.add_apply,h2]
  refine ⟨Y,he,?_,?_⟩
  · intro w
    have hd (r : ℝ) : 2*r*⟪Lp.const 2 P w,Y⟫ ≤ c := by
      let W := r • Lp.const 2 P w
      have ht : Tendsto (fun j => ‖W + Z j‖^2) atTop (𝓝 (‖W‖^2+c)) := by
        refine (tendsto_const_nhds.add hc).congr fun j => ?_
        simp [norm_add_sq_real,W,real_inner_smul_left,hz]
      have ha := shifted_fatou hy W ht
      rw [← same,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)] at ha
      have hpos : 0 ≤ ‖W‖^2+c := ge_of_tendsto ht (Eventually.of_forall fun _ => sq_nonneg _)
      have hs := (ENNReal.ofReal_le_ofReal_iff hpos).mp ha
      rw [norm_add_sq_real,show W = r • Lp.const 2 P w from rfl,real_inner_smul_left] at hs
      nlinarith [sq_nonneg ‖Y‖]
    by_contra hn
    have hh := hd ((c+1) / ⟪Lp.const 2 P w,Y⟫ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_mul_cancel₀ _ hn] at hh
    linarith
  · rw [sq_Lp]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hb
    filter_upwards [he] with ω hw
    rw [hw]

/-- Definition by elementary approximation for the direct count measure.
Input convergence is in L² of the product measure, output convergence
is in probability only. No estimates or differences of sums are inputs. -/
def CountEquation (P : Measure Ω) (N : Set Plane → Ω → ℕ)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k) (γ : ℝ) (v : Paths.Field Ω)
    (T : ℕ) : Prop :=
  ∃ (G : Lp (H T) 2 (P.prod (Clock.spaceTime T)))
    (J : ℕ → Lp (H T) 2 (P.prod (Clock.spaceTime T))) (Z : ℕ → Lp (H T) 2 P),
    (∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2) ∧
    (∀ j, SimpleCount P (Clock.spaceTime T) T k N (J j) (Z j)) ∧
    Tendsto J atTop (𝓝 G) ∧
    TendstoInMeasure P (fun j ω => Z j ω) atTop (fun ω => X T v ω - deterministic T μ hk)

omit [IsProbabilityMeasure P] in
/-- The usual L² closure of the graph of elementary compensated integrals
also gives the weaker count equation. The approximation sequence is extracted
from the graph membership of the integrand and its integral. -/
theorem count_of_closure {N : Set Plane → Ω → ℕ}
    {μ : FiniteMeasure ℝ} {b : Scheme 2} {hk : 0 < k}
    {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))} {Y : Lp (H T) 2 P}
    (hG : ∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2)
    (hI : (G,Y) ∈ closure {q | SimpleCount P (Clock.spaceTime T) T k N q.1 q.2})
    (hX : ∀ᵐ ω ∂P, X T v ω = deterministic T μ hk + Y ω) :
    CountEquation P N μ b hk γ v T := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hI
  refine ⟨G,fun j => (f j).1,fun j => (f j).2,hG,hf,(continuous_fst.tendsto _).comp ht,?_⟩
  refine (tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto _).comp ht)).congr (fun _ => EventuallyEq.rfl) ?_
  filter_upwards [hX] with ω hw
  simp [hw]

variable (μ : FiniteMeasure ℝ) (b : Scheme 2) (hk : 0 < k) (h₂ : Admissible 2 γ)
    {N : Set Plane → Ω → ℕ}

omit [IsProbabilityMeasure P] in
theorem kernel_energy (hp : Paths.PredictableField F.predictable v)
    {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))}
    (he : ∀ᵐ p ∂P.prod (Clock.spaceTime T), G p =
      (coefficient b γ k p.2.2 (v p.2.1.toNNReal p.1 p.2.2)).toReal •
        kernel T p.2.1.toNNReal p.2.2) :
    ‖G‖ₑ^2 = ∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P := by
  let A := ContinuousLinearMap.id ℝ (H T)
  let f : Ω × Plane → ℝ≥0∞ := fun p => ‖amp A b γ k v p.1 p.2‖ₑ ^ (2:ℝ)
  have hm : Measurable f := (amp_meas A b γ k hp).eNorm.pow_const (2:ℝ)
  rw [sq_Lp]
  refine Eq.trans ?_ (lintegral_prod (μ:=P) (ν:=Clock.spaceTime T) f hm.aemeasurable)
  apply lintegral_congr_ae
  filter_upwards [he] with p hw
  change ‖G p‖ₑ^2 = ‖amp A b γ k v p.1 p.2‖ₑ ^ (2:ℝ)
  rw [hw,← ofReal_norm,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,mul_comm,
    amp,Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
  norm_num [A]

theorem direct_limit [F.IsComplete P] (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : CountEquation P N μ b hk γ v T) :
    ∃ U : Lp (H T) 2 P, (∀ᵐ ω ∂P, U ω = X T v ω) ∧
      (∀ w : H T, Integrable (fun ω => ⟪w,X T v ω⟫) P ∧
        (∫ ω, ⟪w,X T v ω⟫ ∂P) = ⟪w,deterministic T μ hk⟫) ∧
      ‖U‖ₑ^2 ≤ ‖deterministic T μ hk‖ₑ^2 +
        2 * (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) := by
  obtain ⟨G,J,Z,hG,hstep,hJ,hy⟩ := hs
  have hc (j) := cells_moments (of_countSum hk (simple_count_sum hk (hstep j)))
  have ht : Tendsto (fun j => ‖Z j‖^2) atTop (𝓝 (2*‖G‖^2)) :=
    (tendsto_const_nhds.mul (hJ.norm.pow 2)).congr (fun j => (hc j).2.symm)
  have hm : AEStronglyMeasurable (fun ω => X T v ω - deterministic T μ hk) P :=
    ((X_meas T hp (path_rep hv)).sub
    (measurable_const (a:=deterministic T μ hk))).aestronglyMeasurable
  obtain ⟨M,ha,hz,hsq⟩ := probability_limit hy hm ht (fun j => (hc j).1)
  let d := deterministic T μ hk
  let U := Lp.const 2 P d + M
  have hu : ∀ᵐ ω ∂P, U ω = X T v ω := by
    filter_upwards [Lp.coeFn_add (Lp.const 2 P d) M,Lp.coeFn_const 2 P d,ha] with ω hw hw' hw''
    rw [show U = _ from rfl,hw,Pi.add_apply,hw',hw'']
    exact add_sub_cancel _ _
  refine ⟨U,hu,?_,?_⟩
  · intro w
    have hi : (fun ω => ⟪(Lp.const 2 P w) ω,U ω⟫) =ᵐ[P] (fun ω => ⟪w,X T v ω⟫) := by
      filter_upwards [hu,Lp.coeFn_const 2 P w] with ω hw hw'
      rw [hw,hw']; rfl
    refine ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr hi,?_⟩
    rw [← integral_congr_ae hi,← L2.inner_def,show U = Lp.const 2 P d + M from rfl,
      inner_add_right,hz,add_zero,L2.inner_def]
    refine Eq.trans ?_ (show (∫ _ : Ω, ⟪w,d⟫ ∂P) = ⟪w,d⟫ by simp)
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 P w,Lp.coeFn_const 2 P d] with ω hw hw'
    rw [hw,hw']; rfl
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm,kernel_energy b hp hG] at hsq
    norm_num at hsq
    refine le_trans ?_ (add_le_add le_rfl hsq)
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),show U = Lp.const 2 P d + M from rfl,
      norm_add_sq_real,hz,mul_zero,add_zero,Lp.norm_const _ _ _ (by norm_num),probReal_univ,
      Real.one_rpow,mul_one,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm]

-- Reuse the absorption argument with an inequality in place of an isometry.
include h₂ in
theorem direct_uniform [F.IsComplete P] (hT : 0 < T) (hn : 2 ≤ k)
    (hp : Paths.PredictableField F.predictable v) (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : CountEquation P N μ b hk γ v T) :
    (∫⁻ ω, normP (Clock.spaceTime T) 2 (V v) ω ∂P) ≤ nativeBound T μ γ := by
  obtain ⟨U,hu,hex,hiso⟩ := direct_limit μ b hk hp hv hs
  have hu' : (fun ω => ‖U ω‖ₑ) =ᵐ[P] normP (Clock.spaceTime T) 2 (V v) := by
    filter_upwards [hu,normP_eq T hp (path_rep hv)] with ω hw hw'
    exact (congrArg (fun x : H T => ‖x‖ₑ) hw).trans hw'
  have heat := expected_mean μ hk T hp (path_rep hv) hex
  have hmass : (∫⁻ ω, mass (Clock.spaceTime T) (V v) ω ∂P) = startMass T μ := by
    unfold mass
    rw [lintegral_lintegral_swap (V_meas hp).aemeasurable,lintegral_congr_ae heat,strip_box]
    exact heat_mass μ (by exact_mod_cast hT) hn
  have hl : 0 < 2-2*γ := by linarith [h₂.sub]
  have hh : 0 ≤ 2*γ-1 := by linarith [h₂.low]
  have hm : Measurable (mass (Clock.spaceTime T) (V v)) := (V_meas hp).lintegral_prod_right'
  have hsq : (∫⁻ ω, costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ∂P) ≤
      Tight.radius T ^ 2 * startMass T μ ^ (2-2*γ) * (‖U‖ₑ^2) ^ (2*γ-1) := by
    have hf : Tight.radius T ^ 2 ≠ ∞ := ENNReal.pow_ne_top (radius_fin T)
    have hi := product_powers P hm ((Lp.stronglyMeasurable U).measurable.eNorm.pow_const (2:ℕ))
      hl hh (by ring)
    rw [hmass,← sq_Lp] at hi
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right hi _)
    rw [← lintegral_const_mul' _ _ hf]
    apply lintegral_mono_ae
    filter_upwards [hu'] with ω hw
    change ‖U ω‖ₑ = _ at hw
    rw [hw]
    exact cost_sq b h₂ hp ω
  rw [← lintegral_congr_ae hu',← eLpNorm_one_eq_lintegral_eNorm
    (Lp.stronglyMeasurable U).aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [← Lp.eNorm_def]
  have hs' : ‖U‖ₑ ≤ 1 + ‖U‖ₑ^2 := by
    rcases le_total ‖U‖ₑ 1 with hu|hu
    · exact hu.trans le_self_add
    · exact (show ‖U‖ₑ ≤ ‖U‖ₑ^2 by rw [sq]; exact le_mul_of_one_le_right zero_le hu).trans le_add_self
  refine hs'.trans (add_le_add le_rfl (absorb_sq (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (radius_fin T) (measure_ne_top _ _)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (radius_fin T))
      (ENNReal.rpow_ne_top_of_nonneg hl.le (startMass_fin T μ)))) hh (by linarith [h₂.sub]) ?_))
  refine hiso.trans ?_
  exact add_le_add (pow_le_pow_left (deterministic_bound T μ hk) 2)
    ((mul_le_mul_right hsq 2).trans_eq (mul_assoc _ _ _).symm)

end Direct

theorem clock_direct [∀ n, (Fn n).IsComplete (Pn n)]
    (b : Scheme 2) (h : Admissible 2 γ) (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (counts : ∀ n, 2 ≤ n → Set Plane → Ωn n → ℕ)
    (hs : ∀ n (hn : 2 ≤ n) (m : ℕ), 0 < m →
      CountEquation (Pn n) (counts n hn) μ b (by omega : 0 < n) γ (u n) m)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u := by
  apply clock_of_estimates μ b h u ht hp finite mean
  constructor
  · obtain ⟨N,hN⟩ := exists_nat_gt t
    have hpos : 0 < N := by exact_mod_cast ht.trans_lt hN
    refine lt_of_le_of_lt ?_ (nativeBound_fin μ h N).lt_top
    refine iSup_le fun n => iSup_le fun hn => ?_
    exact (lintegral_mono (norm_restrict hN.le (V (u n)))).trans
      (direct_uniform (N:=counts n hn) μ b (by omega : 0 < n) h hpos hn (hp n hn) (hv n hn) (hs n hn N hpos))
  · intro n hn S _
    let : SFinite (box t) := by unfold box; infer_instance
    exact expectation_interp (P:=Pn n) (box t) S b h n (hp n hn)

/-- The finite-scheme representations. Each constructor supplies only
the driver and its Hilbert equation. -/
inductive DriverForm (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (Fn : ∀ n, Filtration ℝ≥0 (mn n)) (μ : FiniteMeasure ℝ) (γ : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : ∀ a, Scheme a → Prop where
  | Truncated {δ : Index} {b : Scheme δ.val}
      (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
      (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
        FiniteOn (Pn n) (Driven.observed (D n hn) (truncated δ (by omega : 0 < n)))
          ((intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(n:ℝ)) (n:ℝ)))
          μ b (by omega : 0 < n) γ (u n) N) :
      DriverForm Pn Fn μ γ u δ.val b
  | Atomic {δ : Index} {b : Scheme 2}
      (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
      (hs : ∀ n (hn : 2 ≤ n) (N : ℕ), 0 < N →
        FiniteOn (Pn n) (Driven.observed (D n hn) (atomic δ (by omega : 0 < n)))
          (((volume : Measure ℝ).comap NNReal.toReal).prod
            (volume.prod (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ)))))
          μ b (by omega : 0 < n) γ (u n) N) :
      DriverForm Pn Fn μ γ u 2 b
  | Direct {b : Scheme 2} (N : ∀ n, 2 ≤ n → Set Plane → Ωn n → ℕ)
      (hs : ∀ n (hn : 2 ≤ n) (m : ℕ), 0 < m →
        CountEquation (Pn n) (N n hn) μ b (by omega : 0 < n) γ (u n) m) :
      DriverForm Pn Fn μ γ u 2 b

/-- The marked clock for every real strip and either coefficient scheme.
The supplied second moments and heat means are on the requested strip only. -/
theorem marked_clock [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b)
    (finite : FieldSecond Pn t u) (mean : FieldMean Pn μ t u) :
    StripClock Pn t b γ u ∧ SeparateClock Pn t b γ u := by
  suffices hc : StripClock Pn t b γ u from ⟨hc,separate_clock b u hc⟩
  cases driver with
  | Truncated D hs => exact clock_truncated μ D _ h u ht hp hv hs finite mean
  | Atomic D hs => exact clock_atomic μ D _ h u ht hp hv hs finite mean
  | Direct N hs => exact clock_direct μ _ h u ht hp hv N hs finite mean

end SHEUnified.K2

import Unified.Theory07.MeshContinuity

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}


open TopologicalSpace BrownianReal

def sampleTimes : Set ℝ≥0 := range (denseSeq ℝ≥0)

theorem dense_times : Dense sampleTimes := denseRange_denseSeq ℝ≥0
theorem countable_times : sampleTimes.Countable := countable_range _

/-- Extend the restriction to the countable dense set. This regularization is
a modification, not an assertion of simultaneous equality for the raw process. -/
def modification (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  dense_times.extend (fun s : sampleTimes => W s ω) t

theorem modification_ae (h : IsPreBrownianReal W P) (t : ℝ≥0) :
    W t =ᵐ[P] modification W t := by
  filter_upwards [regular_ae h (countable_times.insert t)] with ω hw
  exact (dense_times.extend_eq_of_tendsto (regular_tendsto hw)).symm

theorem modification_brownian (h : IsPreBrownianReal W P) :
    IsBrownianReal (modification W) P where
  toIsPreBrownianReal := h.congr (modification_ae h)
  cont := (regular_ae h countable_times).mono fun _ hw => regular_extension dense_times hw

def rawMeasure : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance rawProb : IsProbabilityMeasure rawMeasure := by
  unfold rawMeasure
  infer_instance

def rawCoord (t : ℝ≥0) (w : ℝ≥0 → ℝ) := w t

theorem raw_pre : IsPreBrownianReal rawCoord rawMeasure where
  hasLaw I := by
    exact ⟨(Finset.measurable_restrict I).aemeasurable,
      isProjectiveLimit_projectiveLimit (α := fun _ : ℝ≥0 => ℝ)
        isProjectiveMeasureFamily_projectiveFamily I⟩

def Wiener : Measure PathR := wiener (modification rawCoord) rawMeasure

instance Wiener_probability : IsProbabilityMeasure Wiener :=
  wiener_prob (modification_brownian raw_pre)

theorem Wiener_brownian : IsBrownianReal coord Wiener :=
  wiener_coord (modification_brownian raw_pre)

theorem Wiener_unique : ∃! Q : Measure PathR, IsBrownianReal coord Q :=
  ⟨Wiener,Wiener_brownian,fun _ hg => path_law_unique hg Wiener_brownian⟩

omit [IsProbabilityMeasure P] in
theorem Wiener_survival (h : IsBrownianReal W P) (J : ℕ) (u K q : ℝ) :
    survival W P J u K q = iterateOne (windowRow Wiener) (plan J u K q J) :=
  window_survival h Wiener_brownian J u K q

theorem Wiener_frozen (J : ℕ) (u K q x : ℝ) :
    Wiener.real (halfFailure (fun _ => x) coord J u K q)ᶜ =
      iterateOne (windowRow Wiener) (plan J u K q J) x :=
  window_frozen Wiener_brownian Wiener_brownian J u K q x

theorem Wiener_integral (ν : Measure ℝ) [IsFiniteMeasure ν] (J : ℕ) (u K q : ℝ) :
    Integrable (iterateOne (windowRow Wiener) (plan J u K q J)) ν ∧
    (∫ x, survival coord Wiener J u K q x ∂ν) =
      ∫ x, iterateOne (windowRow Wiener) (plan J u K q J) x ∂ν :=
  window_integral Wiener_brownian Wiener_brownian ν J u K q

/-- A genuinely measurable continuous-path modification on the input space.
The exceptional set may depend on t for a pre-Brownian input. -/
theorem measurable_version (h : IsPreBrownianReal W P) :
    ∃ Y : Ω → PathR, Measurable Y ∧ HasLaw Y Wiener P ∧
      ∀ t, W t =ᵐ[P] fun ω => Y ω t := by
  have hg := modification_brownian h
  have hm := pathOf_meas hg
  refine ⟨hm.mk _,hm.measurable_mk,(path_law hg Wiener_brownian).congr hm.ae_eq_mk.symm,?_⟩
  intro t
  filter_upwards [modification_ae h t,pathOf_ae hg,hm.ae_eq_mk] with ω he hv hw
  rw [← hw,hv,he]

omit [IsProbabilityMeasure P] in
theorem continuous_version (h : IsBrownianReal W P) :
    ∃ Y : Ω → PathR, Measurable Y ∧ HasLaw Y Wiener P ∧
      ∀ᵐ ω ∂P, ∀ t, W t ω = Y ω t := by
  have hm := pathOf_meas h
  refine ⟨hm.mk _,hm.measurable_mk,(path_law h Wiener_brownian).congr hm.ae_eq_mk.symm,?_⟩
  filter_upwards [pathOf_ae h,hm.ae_eq_mk] with ω hv hw t
  rw [← hw,hv]

theorem Wiener_split (T : ℝ≥0) :
    Wiener.map (fun w => (past T w,future T w)) = (Wiener.map (past T)).prod Wiener :=
  split_paths Wiener_brownian T

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {μ : Measure Ξ}
  {ℱ : Filtration Clock mΞ} {M B : Clock → Ξ → ℝ} {A : Set Ξ} {law₀ : Ξ → Measure ℝ}

theorem Wiener_startMean_iff (J : ℕ) (u : Clock) (K q C : ℝ) :
    StartMean μ ℱ M B A law₀ coord Wiener J u K q C ↔
    ∀ᵐ z ∂μ, (z ∉ A → M startTime z = 0) ∧ (z ∈ A →
      0 ≤ M startTime z ∧ IsProbabilityMeasure (law₀ z) ∧ Integrable (fun x => x^4) (law₀ z) ∧
      (∫ x, x^4 ∂law₀ z) ≤ C*s J ^ 2 ∧
      μ[B u | ℱ startTime] z = M startTime z *
        ∫ x, iterateOne (windowRow Wiener) (plan J u K q J) x ∂law₀ z) :=
  startMean_iff_windows Wiener_brownian Wiener_brownian J u K q C

#print axioms dense_times
#print axioms countable_times
#print axioms modification_ae
#print axioms modification_brownian
#print axioms raw_pre
#print axioms Wiener_brownian
#print axioms Wiener_unique
#print axioms Wiener_survival
#print axioms Wiener_frozen
#print axioms Wiener_integral
#print axioms measurable_version
#print axioms continuous_version
#print axioms Wiener_split
#print axioms Wiener_startMean_iff
end Unified.Theory07.Killing

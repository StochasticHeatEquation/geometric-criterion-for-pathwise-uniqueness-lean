import MarkedEnergy

/-! The cutoff witness has actual one-system equations and reads. Neither
integrand convergence nor a rate of convergence is a field. u 0 is padding. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ} {X : Grids Ω}
    {U : Ω → FiniteMeasure ℝ}

def coef (T : ℝ) (A : Set ℝ) (ξ γ : ℝ) (q : ℝ → ℝ)
    (f : ℝ≥0 → Ω → ℝ → ℝ) := response A ξ γ q (window T f)

theorem coef_pred (ha : Convex ℝ A) {q : ℝ → ℝ} (hq : Measurable q)
    (p : PredictableField F f) : PredictableField F (coef T A ξ γ q f) :=
  response_pred ha _ _ hq (window_pred _ p)

theorem coef_mem (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {q : ℝ → ℝ} (hq : Measurable q) (p : PredictableField F f)
    (i : MemLp (frame T f) 2 (planeNoise P)) :
    MemLp (plain (coef T A ξ γ q f)) 2 (baseMeasure P) :=
  response_L2 hξ hg hg' ha hq (L2_transfer (window_pred T p) i)

omit [IsProbabilityMeasure P] in
theorem frame_energy [SFinite P] (T : ℝ) (f g : ℝ≥0 → Ω → ℝ → ℝ) :
    (∫ z, (plain (window T f) z - plain (window T g) z)^2 ∂baseMeasure P) =
      ∫ z, (frame T f z - frame T g z)^2 ∂planeNoise P := by
  rw [← base_integral]
  · simp [plain,reindex,frame,zeroExtendField]
  · intro z hz
    simp [frame,zeroExtendField,not_le.mpr hz]


/-- Two truncated mild equations and terminal reads under the original law.
Time endpoints can use predictable representatives up to product null sets. -/
structure MildCut (D : Stable.MarkedPRM a P F) (S : Strip) (μ : Measure ℝ)
    (T : ℝ) (A : Set ℝ) (ξ γ : ℝ) (ha : Convex ℝ A) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (X : Grids Ω) (U : Ω → FiniteMeasure ℝ) (k : ℕ) where
  f : ℝ≥0 → Ω → ℝ → ℝ
  u : ℕ → ℝ≥0 → Ω → ℝ → ℝ
  p : PredictableField F f
  pn : ∀ n, PredictableField F (u n)
  i : MemLp (frame T f) 2 (planeNoise P)
  j : ∀ n, MemLp (frame T (u n)) 2 (planeNoise P)
  continuum : FreeRow D S (show 0 < (k:ℝ)+1 by positivity) μ T (frame T f)
    (emit A ξ γ loc (frame T f))
  discrete : ∀ n, GridRow D S (show 0 < (k:ℝ)+1 by positivity) μ (n+2) T
    (frame T (u (n+1))) (emit A ξ γ (midpoint (n+2) ∘ loc) (frame T (u (n+1))))
  meshRead : ∀ n (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (terminal X n ω) = factor (n+2) T μ g +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (grid_meas (n+1) T g) (grid_bound (n+1) T g)
        (coef_pred ha (midpoint_meas (n+2)) (pn (n+1)))
        (coef_mem ha hξ hg hg' (midpoint_meas (n+2)) (pn (n+1)) (j (n+1))) ω
  continuumRead : ∀ (g : ℝ →ᵇ ℝ), ∀ᵐ ω ∂P, ω ∈ clearMarks D S k →
    observe g (U ω) = (∫ y, ∫ x, heatKernel T (x-y) * g x ∂volume ∂μ) +
      compensated D (show 0 < (k:ℝ)+1 by positivity) (strip_le S)
        (line_meas T g) (line_bound T g) (coef_pred ha measurable_id p)
        (coef_mem ha hξ hg hg' measurable_id p i) ω

variable {ha : Convex ℝ A} {hξ : 0 < ξ} {hg : 0 ≤ γ} {hg' : γ ≤ 1}

theorem MildCut.field_limit (r : MildCut D S μ T A ξ γ ha hξ hg hg' X U k) (hT : 0 < T) :
    Tendsto (fun n => ∫ z, (plain (window T (r.u n)) z - plain (window T r.f) z)^2
      ∂baseMeasure P) atTop (𝓝 0) := by
  simp_rw [frame_energy]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact marked_field_limit (Z := fun n => frame T (r.u (n+1))) hT hξ hg hg' ha
    (frame_confined T r.f) (fun n => frame_confined _ _)
    (window_pred T r.p).measurable_zeroExtend
    (fun n => (window_pred T (r.pn (n+1))).measurable_zeroExtend)
    r.i (fun n => r.j (n+1)) r.discrete r.continuum

theorem MildCut.response_limit' (r : MildCut D S μ T A ξ γ ha hξ hg hg' X U k) (hT : 0 < T) :
    Tendsto (fun n => ∫ z, (plain (coef T A ξ γ (midpoint (n+1)) (r.u n)) z -
      plain (coef T A ξ γ id r.f) z)^2 ∂baseMeasure P) atTop (𝓝 0) :=
  response_limit (u := fun n => window T (r.u n)) hξ hg hg' ha
    (L2_transfer (window_pred T r.p) r.i)
    (fun n => L2_transfer (window_pred T (r.pn n)) (r.j n)) (r.field_limit hT)

def MildCut.toRead (r : MildCut D S μ T A ξ γ ha hξ hg hg' X U k) (hT : 0 < T) :
    CutRead D S μ T X U k where
  f := coef T A ξ γ id r.f
  u := fun n => coef T A ξ γ (midpoint (n+1)) (r.u n)
  pred := coef_pred ha measurable_id r.p
  sq := coef_mem ha hξ hg hg' measurable_id r.p r.i
  predn := fun n => coef_pred ha (midpoint_meas (n+1)) (r.pn n)
  sqn := fun n => coef_mem ha hξ hg hg' (midpoint_meas (n+1)) (r.pn n) (r.j n)
  energy := r.response_limit' hT
  grid := r.meshRead
  line := r.continuumRead

theorem joint_from_mild {ι : Type*} [Countable ι] {μ₀ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ₀ i)] {Z : ι → Grids Ω} {N : ι → Ω → FiniteMeasure ℝ}
    (hT : 0 < T)
    (h : ∀ i k, Nonempty (MildCut D S (μ₀ i) T A ξ γ ha hξ hg hg' (Z i) (N i) k))
    (hm : ∀ i n, Measurable (Z i n))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E}
    (hc : Continuous ψ) :
    TendstoInMeasure P (fun n ω => ψ (fun i => terminal (Z i) n ω)) atTop
      (fun ω => ψ (fun i => N i ω)) :=
  stable_joint (D := D) (S := S) (μ₀ := μ₀) hT
    (fun i k => (h i k).map (fun r => r.toRead hT)) hm hc

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.frame_energy
#print axioms Unified.Theory12.DC30.frame_energy
#check Unified.Theory12.DC30.MildCut.field_limit
#print axioms Unified.Theory12.DC30.MildCut.field_limit
#check Unified.Theory12.DC30.MildCut.response_limit'
#print axioms Unified.Theory12.DC30.MildCut.response_limit'
#check Unified.Theory12.DC30.MildCut.toRead
#print axioms Unified.Theory12.DC30.MildCut.toRead
#check Unified.Theory12.DC30.joint_from_mild
#print axioms Unified.Theory12.DC30.joint_from_mild

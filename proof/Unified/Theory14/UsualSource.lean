import Unified.Theory14.UsualCompensation

/-! Completion projection as in Actual.PoissonSource, now for a lattice
of full-axis sources. Only Space D uses the standard Borel structure. -/
open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open Unified.Theory14.Events
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source.Lift

abbrev Outcome (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] :=
  NullMeasurableSpace (Space D) (law D δ)

abbrev prob (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] : Measure (Outcome D δ) :=
  (law D δ).completion

instance prob_prob (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] :
    IsProbabilityMeasure (prob D δ) := ⟨measure_univ (μ := law D δ)⟩

def projection (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] (ω : Outcome D δ) : Space D := ω

theorem projection_preserving (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] :
    MeasurePreserving (projection D δ) (prob D δ) (law D δ) := by
  have h : Measurable (projection D δ) := (measurable_id.nullMeasurable (μ := law D δ)).measurable'
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs]
  rfl

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type} [m : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → Space D}

omit [IsProbabilityMeasure Q] in
theorem push (hy : MeasurePreserving Y Q (law D (fullIntensity L T)))
    {E : Type} [MeasurableSpace E] {f : Space D → E} (hf : Measurable f) :
    Q.map (fun ω => f (Y ω)) = (law D (fullIntensity L T)).map f :=
  (Measure.map_map hf hy.measurable).symm.trans (congrArg (fun μ : Measure (Space D) => μ.map f) hy.map_eq)

theorem axis_pull (hy : MeasurePreserving Y Q (law D (fullIntensity L T))) :
    AxisPRM Q L T (driver Y) := by
  refine ⟨fun i => (site_meas i).comp hy.measurable,?_,?_,?_⟩
  · intro i B mb fb
    exact (push hy (eval_meas i mb)).trans (site_law i B mb fb)
  · intro i n B mb fb hd
    simp only [driver,on_site i]
    exact pull_independent ((project _ i).comp hy) B mb fb hd
  · have hm (i : ↥D) : Measurable (driver Y i.val) := (site_meas i).comp hy.measurable
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    have hv : Measurable (fun ω : Space D => fun i : ↥D => noise D i.val ω) :=
      measurable_pi_iff.mpr site_meas
    rw [show Q.map (fun ω => fun i : ↥D => driver Y i.val ω) = _ from push hy hv,
      (sites D (fullIntensity L T)).map_fun_eq_pi_map (fun i => (site_meas i).aemeasurable)]
    exact congrArg Measure.pi (funext fun i => (push hy (site_meas i)).symm)

theorem canonical (L : Model D) (T : ℝ≥0) :
    let δ := fullIntensity L T
    let P := prob D δ
    let N := driver (projection D δ)
    let F := usual P (recorded (projection_preserving D δ).measurable)
    P.IsComplete ∧ F.IsComplete P ∧ F.IsRightContinuous ∧ AxisPRM P L T N ∧
      SitePRM P L T (positive N) ∧
      (∀ t, Indep (F t) (later (projection D δ) t) P) ∧
      (∀ (i : ↥D) t, Measurable[F t] (fun ω => (N i.val ω).restrict (past t))) ∧
      ∀ (i : ℤ), i ∈ D → ∀ g : Test (Outcome D δ),
        Measurable[F.predictable.prod inferInstance] g →
        Measurable (fun ω => ∫⁻ p, g ((p.1,ω),p.2) ∂N i ω) ∧
        (∫⁻ ω, ∫⁻ p, g ((p.1,ω),p.2) ∂N i ω ∂P) =
          ∫⁻ ω, ∫⁻ s, ∫⁻ z, ∫⁻ a, g ((s,ω),z,a) ∂volume ∂K L ∂dt T ∂P := by
  let h := projection_preserving D (fullIntensity L T)
  exact ⟨inferInstance,inferInstance,inferInstance,axis_pull h,(axis_pull h).toSite,
    right_future h,usual_adapted h,full_compensation h⟩

variable [Q.IsComplete] (hy : MeasurePreserving Y Q (law D (fullIntensity L T))) {b : ℝ}

theorem source_layer (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0 × Ω → ℤ → ℝ)
    (hq : ∀ i ∈ D, Measurable[(usual Q (recorded hy.measurable)).predictable] (threshold L τ u i))
    (hb : ∀ i ∈ D, ∀ x, threshold L τ u i x ≤ b) :
    ∃ W : ↥D → Ω → List Point, (∀ i, Measurable (W i)) ∧
    ∀ᵐ ω ∂Q, (arrivals L (driver Y) τ u ω).Finite ∧
      InjOn time (points D (positive (driver Y)) ω) ∧
      ∀ i : ↥D, Ordered (W i ω) ∧
        (∀ p, p ∈ W i ω ↔ (i.val,p) ∈ arrivals L (driver Y) τ u ω) ∧
        driver Y i.val ω (accept (threshold L τ u i.val) ω) = ((W i ω).length : ℝ≥0∞) ∧
        (rawJump (driver Y i.val) (threshold L τ u i.val) ω).toReal / L.l =
          ((W i ω).map (fun p => p.2.1)).sum / L.l := by
  obtain ⟨W,hm,hw⟩ := layer (axis_pull hy).toSite τ u hq hb
  refine ⟨W,hm,?_⟩
  filter_upwards [hw] with ω h
  simp only [arrivals_positive,same_count,same_jump] at h
  exact ⟨finite_of_lists (fun i => W i ω) (fun i => (h.2 i).2.1),h⟩

end Unified.Theory14.Source.Lift

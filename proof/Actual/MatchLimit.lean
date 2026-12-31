import Actual.StripMarks
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {Q : Measure (Ω × State)} [IsProbabilityMeasure Q]

variable {Λ : Type*} [l : MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure R]

theorem vanish_limit {x : ℕ → Ω → ℝ} {y : Λ → ℝ}
    (h : TendstoInMeasure P x atTop (fun _ => 0))
    (hl : TendstoInDistribution x atTop y (fun _ => P) R) :
    ∀ᵐ z ∂R, y z = 0 := by
  have h₁ := (h.tendstoInDistribution hl.forall_aemeasurable).tendsto
  have he := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl.tendsto h₁)
  change R.map y = P.map (fun _ => (0:ℝ)) at he
  rw [← ae_map_iff hl.aemeasurable_limit (measurableSet_singleton (0:ℝ)),he,
      ae_map_iff measurable_const.aemeasurable (measurableSet_singleton (0:ℝ))]
  exact ae_of_all _ fun _ => rfl

abbrev Diagnostics := (ℕ → State) × ArrayR

theorem match_limit {X : ℕ → Ω → State} {A : Ω → ArrayR} {G : Ω → Diagnostics}
    (hg : ∀ ω, (G ω).2 = A ω)
    (ht : ∀ q, TendstoInMeasure P (fun n ω => (X n ω).2 q) atTop (fun ω => A ω q))
    (hl : TendstoInDistribution (fun n ω => (G ω,X n ω)) atTop
      (fun z => (G z.1,z.2)) (fun _ => P) Q) :
    ∀ᵐ z ∂extended Q, (added Q z).2 = A (outcome Q z) := by
  have he (q : ℕ) : ∀ᵐ z ∂Q, z.2.2 q = A z.1 q := by
    let f : Diagnostics × State → ℝ := fun p => p.2.2 q - p.1.2 q
    have hf : Continuous f := by unfold f; fun_prop
    have hz : TendstoInMeasure P (fun n ω => f (G ω,X n ω)) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simp only [f,hg,sub_zero]
      exact tendstoInMeasure_iff_norm.mp (ht q) ε hε
    have hlim := hl.continuous_comp hf
    filter_upwards [vanish_limit hz hlim] with z h
    change z.2.2 q - (G z.1).2 q = 0 at h
    rw [hg] at h
    exact sub_eq_zero.mp h
  filter_upwards [show ∀ᵐ z ∂extended Q, ∀ q, (added Q z).2 q = A (outcome Q z) q from
    ae_all_iff.mpr he] with z hz
  exact funext hz

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem transport_prob {Y : Λ → Ω} (hy : MeasurePreserving Y R P) {x : ℕ → Ω → ℝ}
    (hx : ∀ n, Measurable (x n)) {g : Ω → ℝ} (hg : Measurable g)
    (ht : TendstoInMeasure P x atTop g) :
    TendstoInMeasure R (fun n => x n ∘ Y) atTop (g ∘ Y) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine (tendstoInMeasure_iff_norm.mp ht ε hε).congr' (Eventually.of_forall ?_)
  intro n
  rw [← hy.map_eq,Measure.map_apply hy.measurable
    (show MeasurableSet {a | ε ≤ ‖x n a - g a‖} from measurableSet_le measurable_const (((hx n).sub hg).norm))]
  rfl

variable [F.IsComplete P] [F.IsRightContinuous] {J : Filtration ℝ≥0 l}
  [J.IsComplete R] [J.IsRightContinuous]

theorem stable_pull (D : MarkedPRM δ P F) (B : MarkedPRM δ R J)
    {Y : Λ → Ω} (hy : MeasurePreserving Y R P) (hb : B.N = D.N ∘ Y)
    {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop) :
    stable B =ᵐ[R] stable D ∘ Y := by
  have he (q : ℕ) : ∀ᵐ z ∂R, stable B z q = stable D (Y z) q := by
    have h := transport_prob hy (fun n => (measurable_pi_apply q).comp
      (raw_meas D (truncated δ (hp n)))) ((measurable_pi_apply q).comp (stable_meas D))
      (stable_coordinate hp hj D q)
    have he' : (fun n z => Limit.raw B (truncated δ (hp n)) z q) =
        (fun n z => Limit.raw D (truncated δ (hp n)) (Y z) q) := by
      funext n z
      unfold Limit.raw coordinates
      cases Encodable.decode (α:=ℕ × Node) q with
      | none => rfl
      | some p =>
        obtain ⟨i,c⟩ := p
        dsimp only
        split
        · unfold trace finiteNoise Driven.observed
          rw [hb]
          rfl
        rfl
    have hl := stable_coordinate hp hj B q
    rw [he'] at hl
    exact tendstoInMeasure_ae_unique hl h
  filter_upwards [ae_all_iff.mpr he] with z hz
  exact funext hz

end SHEClosed.Actual.Tight

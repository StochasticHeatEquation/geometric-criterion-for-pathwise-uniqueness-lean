import Actual.SeriesJoined
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]
variable [IsProbabilityMeasure P] {Q : Measure (Ω × Bundle I)} [IsProbabilityMeasure Q]

abbrev Monitor (I : Type) := (ℕ → Bundle I) × ArrayR

theorem identify_array {X : ℕ → Ω → Bundle I} {A : Ω → ArrayR} {G : Ω → Monitor I}
    (hg : ∀ ω, (G ω).2 = A ω)
    (ht : ∀ q, TendstoInMeasure P (fun n ω => (X n ω).2 q) atTop (fun ω => A ω q))
    (hl : TendstoInDistribution (fun n ω => (G ω,X n ω)) atTop
      (fun z => (G z.1,z.2)) (fun _ => P) Q) :
    ∀ᵐ z ∂enlarged Q, (newState Q z).2 = A (old Q z) := by
  have he (q : ℕ) : ∀ᵐ z ∂Q, z.2.2 q = A z.1 q := by
    let f : Monitor I × Bundle I → ℝ := fun p => p.2.2 q - p.1.2 q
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
  filter_upwards [show ∀ᵐ z ∂enlarged Q, ∀ q, (newState Q z).2 q = A (old Q z) q from
    ae_all_iff.mpr he] with z hz
  exact funext hz

omit [Countable I] in
theorem enlarged_map (Q : Measure (Ω × Bundle I)) :
    (enlarged Q).map (newState Q) = Q.map Prod.snd := by
  ext s hs
  rw [Measure.map_apply (meas_newState Q) hs,Measure.map_apply measurable_snd hs]
  rfl

/-- Attach a joint limit while preserving the whole original filtration's
events and identifying its second component on the same olds. -/
theorem attach_series {X : ℕ → Ω → Bundle I} {A : Ω → ArrayR}
    (hm : ∀ n, Measurable (X n)) (ha : Measurable A)
    (ht : TightRV (fun _ => P) X)
    (hw : ∀ q, TendstoInMeasure P (fun n ω => (X n ω).2 q) atTop (fun ω => A ω q)) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q), StrictMono φ ∧
      Q.map Prod.fst = P ∧ Relative P (X ∘ φ) Q ∧
      TendstoInDistribution (X ∘ φ) atTop (newState Q) (fun _ => P) (enlarged Q) ∧
      ∀ᵐ z ∂enlarged Q, (newState Q z).2 = A (old Q z) := by
  have : Nonempty (Bundle I) := (nonempty_of_isProbabilityMeasure P).map (X 0)
  let G : Ω → Monitor I := fun ω => (fun n => X n ω, A ω)
  have hg : Measurable G := (Measurable.of_eval hm).prodMk ha
  let x : ℕ → Monitor I → Bundle I := fun n u => u.1 n
  have hx (n) : Measurable (x n) := (measurable_pi_apply n).comp measurable_fst
  obtain ⟨φ,Q,hQ,hφ,hq,hr,hl⟩ := relative_subseq (P:=P) hg hx ht
  have hlim := hl.continuous_comp continuous_snd
  refine ⟨φ,Q,hQ,hφ,hq,hr,⟨hlim.forall_aemeasurable,(meas_newState Q).aemeasurable,?_⟩,
    identify_array (X:=X ∘ φ) (A:=A) (G:=G) (fun _ => rfl) ?_ hl⟩
  · have he : ((enlarged Q).map (newState Q)).toProbabilityMeasure =
        (Q.map (fun p => (G p.1,p.2).2)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (enlarged_map Q)
    rw [he]
    exact hlim.tendsto
  intro q
  rw [tendstoInMeasure_iff_norm]
  exact fun ε hε => (tendstoInMeasure_iff_norm.mp (hw q) ε hε).comp hφ.tendsto_atTop

end SHEClosed.Actual.Tight.Series

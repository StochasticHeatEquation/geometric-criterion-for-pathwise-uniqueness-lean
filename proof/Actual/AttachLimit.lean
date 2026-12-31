import Actual.MatchLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {Q : Measure (Ω × State)} [IsProbabilityMeasure Q]

theorem extended_map (Q : Measure (Ω × State)) :
    (extended Q).map (added Q) = Q.map Prod.snd := by
  ext s hs
  rw [Measure.map_apply (meas_added Q) hs,Measure.map_apply measurable_snd hs]
  rfl

/-- Attach a joint limit while preserving the whole original filtration's
events and identifying its second component on the same outcomes. -/
theorem attach_limit {X : ℕ → Ω → State} {A : Ω → ArrayR}
    (hm : ∀ n, Measurable (X n)) (ha : Measurable A)
    (ht : TightRV (fun _ => P) X)
    (hw : ∀ q, TendstoInMeasure P (fun n ω => (X n ω).2 q) atTop (fun ω => A ω q)) :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q), StrictMono φ ∧
      Q.map Prod.fst = P ∧ Relative P (X ∘ φ) Q ∧
      TendstoInDistribution (X ∘ φ) atTop (added Q) (fun _ => P) (extended Q) ∧
      ∀ᵐ z ∂extended Q, (added Q z).2 = A (outcome Q z) := by
  have : Nonempty State := (nonempty_of_isProbabilityMeasure P).map (X 0)
  let G : Ω → Diagnostics := fun ω => (fun n => X n ω, A ω)
  have hg : Measurable G := (Measurable.of_eval hm).prodMk ha
  let x : ℕ → Diagnostics → State := fun n u => u.1 n
  have hx (n) : Measurable (x n) := (measurable_pi_apply n).comp measurable_fst
  obtain ⟨φ,Q,hQ,hφ,hq,hr,hl⟩ := relative_subseq (P:=P) hg hx ht
  have hlim := hl.continuous_comp continuous_snd
  refine ⟨φ,Q,hQ,hφ,hq,hr,⟨hlim.forall_aemeasurable,(meas_added Q).aemeasurable,?_⟩,
    match_limit (X:=X ∘ φ) (A:=A) (G:=G) (fun _ => rfl) ?_ hl⟩
  · have he : ((extended Q).map (added Q)).toProbabilityMeasure =
        (Q.map (fun p => (G p.1,p.2).2)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (extended_map Q)
    rw [he]
    exact hlim.tendsto
  intro q
  rw [tendstoInMeasure_iff_norm]
  exact fun ε hε => (tendstoInMeasure_iff_norm.mp (hw q) ε hε).comp hφ.tendsto_atTop

end SHEClosed.Actual.Tight

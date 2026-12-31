import Actual.WhiteTransfer
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop) (b : Scheme 2)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
local notation "Vₙ" => (fun n => pairAt (D n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))

theorem raw_visible [IsProbabilityMeasure P] {Z : Ω → State} (hz : Measurable Z)
    (h : RawRealization P F Z) (t : ℝ≥0) : now Z t ≤ F t := by
  apply Measurable.comap_le
  apply Measurable.prodMk
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases hc : 2 ≤ c.1 ∧ start i c ≤ t
    · simp only [pastField,ite_eq_left hc]
      exact (observe_adapted (hZ:=hz.fst) (show pastFilter hz.fst ≤ F from h.visible) hc.1 i).mono
        (F.mono hc.2) le_rfl
    simp only [pastField,ite_eq_right hc]
    exact measurable_const
  · apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
    rintro ⟨i,c⟩
    by_cases hc : 2 ≤ c.1 ∧ stop i c ≤ t
    · simp only [pastRaw,ite_eq_left hc]
      exact (h.adapted i c hc.1).mono (F.mono hc.2) le_rfl
    simp only [pastRaw,ite_eq_right hc]
    exact measurable_const

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)

include hj in
theorem prescribed_joint :
    ∃ (φ : ℕ → ℕ) (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (extended Q) (joined Q F)),
      StrictMono φ ∧ MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ t, (F t).comap (outcome Q) ≤ joined Q F t) ∧
      (∀ A, V.value A = W.value A ∘ outcome Q) ∧
      TendstoInDistribution (fun n => Vₙ (φ n)) atTop
        (fun z => ((added Q z).1,white V z)) (fun n => Pn (φ n)) (extended Q) := by
  obtain ⟨φ,ν,G,B,hφ,h,law⟩ := gaussian_joint D μ hp hj b hg hg'
  let Q := coupled W B (sampleState ν)
  let V := carry_white W B (sample_meas ν) (raw_visible (sample_meas ν) h)
  have hm : Measurable (fun z => ((added Q z).1,white V z)) :=
    (meas_added Q).fst.prodMk (white_meas V)
  refine ⟨φ,Q,inferInstance,V,hφ,coupled_preserves W B,embed_past Q F,fun _ => rfl,
    law.forall_aemeasurable,hm.aemeasurable,?_⟩
  have he : ((extended Q).map (fun z => ((added Q z).1,white V z))).toProbabilityMeasure =
      ((sampleLaw ν).map (fun z => ((sampleState ν z).1,white B z))).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective
      (coupled_state W B (sample_meas ν) (raw_visible (sample_meas ν) h))
  rw [he]
  exact law.tendsto

variable {Λ : Type*} [l : MeasurableSpace Λ] {R : Measure Λ} [IsProbabilityMeasure R]
    {H : Filtration ℝ≥0 l} [H.IsComplete R] [H.IsRightContinuous]

include hg hg' in
/-- The input white noise and the entire input filtration embed in the
extension. The auxiliary marked space is used only for approximation. -/
theorem gaussian_over (B : MarkedPRM δ R H) (hμ : μ ≠ 0) :
    ∃ (Q : Measure (Ω × State)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (extended Q) (joined Q F)),
      MeasurePreserving (outcome Q) (extended Q) P ∧
      (∀ t, (F t).comap (outcome Q) ≤ joined Q F t) ∧
      (∀ A, V.value A = W.value A ∘ outcome Q) ∧
      path (display (Prod.fst ∘ added Q)) = Prod.fst ∘ added Q ∧
      ∃ Y : Paths.Process (Extension Q), Gaussian.Solution V γ μ Y (display (Prod.fst ∘ added Q)) := by
  let k := fun n : ℕ => n+1
  have hpos : ∀ n, 0 < k n := fun _ => Nat.succ_pos _
  have hk : StrictMono k := fun _ _ h => Nat.succ_lt_succ h
  obtain ⟨φ,Q,hQ,V,hφ,hq,hf,he,law⟩ :=
    prescribed_joint (fun _ => B) μ hpos hk.tendsto_atTop .power hg hg' W
  refine ⟨Q,hQ,V,hq,hf,he,?_⟩
  exact Regularity.gaussian_full V (fun _ => B) μ hμ (k:=k ∘ φ) (fun n => hpos (φ n))
    (hk.comp hφ).tendsto_atTop hg hg' (added_past Q F) law

end SHEClosed.Actual.Tight

import Actual.WhiteExtension
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] {Z : Ω → State}
    (hz : Measurable Z) (hl : GridLaw P (Prod.snd ∘ Z))
    (h : RawRealization P F Z)

include h in
theorem generated_past (t : ℝ≥0) (A : NoiseSet) (ht : ∀ x ∈ A.carrier, x.1 ≤ (t:ℝ)) :
    Measurable[F t] (⇑(generatedWhite hz.snd hl A)) := by
  let _ : F.IsComplete P := h.complete
  refine Measurable.mono (closed_observed hz.snd hl ?_ (white_span hz.snd hl A))
    (aug_filter F t) le_rfl
  rintro ⟨⟨i,c⟩,hc⟩ hp
  obtain ⟨b,hb,hb'⟩ := hp.2
  have he : stop i c ≤ t := NNReal.coe_le_coe.mp (hb'.le.trans (ht b hb))
  exact measurable_const.mul ((h.adapted i c hc).mono (F.mono he) le_rfl)

theorem generated_later (t : ℝ≥0) (A : NoiseSet) (ht : ∀ x ∈ A.carrier, (t:ℝ) < x.1) :
    Measurable[aug P (futureGap Z t)] (⇑(generatedWhite hz.snd hl A)) := by
  refine closed_observed hz.snd hl ?_ (white_span hz.snd hl A)
  rintro ⟨⟨i,c⟩,hc⟩ hp
  obtain ⟨a,ha,ha'⟩ := hp.1
  have he : t < start i c := NNReal.coe_lt_coe.mp ((ht a ha).trans ha')
  exact measurable_const.mul (later_known t i hc he)

include h in
def realize_white : WhiteNoise P F where
  value A := ⇑(generatedWhite hz.snd hl A)
  measurable A := (Lp.stronglyMeasurable (generatedWhite hz.snd hl A)).measurable
  gaussian := white_finite hz.snd hl
  past := generated_past hz hl h
  future t := indep_of_indep_of_le (h.future t) le_rfl (iSup_le fun A =>
    (generated_later hz hl t A.val A.property).comap_le)

def canonicalRaw (R : ArrayR) :=
  coordinates (fun i c (_ : Unit) => R (address i c)) ()

theorem canonical_cont : Continuous canonicalRaw := by
  apply continuous_pi
  intro q
  unfold canonicalRaw coordinates
  cases Encodable.decode (α:=ℕ × Node) q with
  | none => exact continuous_const
  | some p =>
    obtain ⟨i,c⟩ := p
    by_cases hc : 2 ≤ c.1
    · simp only [ite_eq_left hc]
      exact continuous_apply _
    simp only [ite_eq_right hc]
    exact continuous_const

omit m in
theorem canonical_fixed {g : ℕ → Node → Ω → ℝ} (ω : Ω) :
    canonicalRaw (coordinates g ω) = coordinates g ω := by
  funext q
  simp only [canonicalRaw,coordinates,address,Encodable.encodek]
  cases Encodable.decode (α:=ℕ × Node) q with
  | none => rfl
  | some p =>
    obtain ⟨i,c⟩ := p
    by_cases hc : 2 ≤ c.1 <;> simp only [hc,ite_true,ite_false]

theorem white_array :
    (fun ω => canonicalRaw (Z ω).2) =ᵐ[P] white (realize_white hz hl h) := by
  have he (i : ℕ) (c : Node) : ∀ᵐ ω ∂P, 2 ≤ c.1 →
      Real.sqrt 2 * generatedWhite hz.snd hl
        ((cell i c).rectangle (start i c) (stop i c)) ω = (Z ω).2 (address i c) := by
    by_cases hc : 2 ≤ c.1
    · exact (block_normal hz.snd hl (i:=i) hc).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ h' => (hc h').elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with ω hw
  funext q
  unfold canonicalRaw white coordinates
  cases Encodable.decode (α:=ℕ × Node) q with
  | none => rfl
  | some p =>
    obtain ⟨i,c⟩ := p
    by_cases hc : 2 ≤ c.1
    · simp only [ite_eq_left hc]
      exact (hw i c hc).symm
    simp only [ite_eq_right hc]

end SHEClosed.Actual.Tight

import DS5Fixed

/-! Disintegrated formulation. Each starting past uses the same fresh
    Poisson law. The start, finite band and causal edit may all depend on
    that past. No uniform exceptional set over the possible starts is used. -/
noncomputable section
open MeasureTheory Set Filter Unified Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.Edited
open scoped NNReal ENNReal
namespace DS5.Config
set_option maxHeartbeats 2200000

variable {a : Index} {T : Input → Input}
def Dominated (a : Index) (T : Input → Input) : Prop :=
  ∃ M : ℝ≥0, (law a).map T ≤ M • law a

theorem dominated_ac (h : Dominated a T) : (law a).map T ≪ law a := by
  obtain ⟨M,hM⟩ := h
  intro B hb
  apply measure_mono_null (subset_toMeasurable (law a) B)
  exact le_zero_iff.mp ((Measure.le_iff.mp hM _
    (measurableSet_toMeasurable (law a) B)).trans (by simp [measure_toMeasurable,hb]))

variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {A : Set ℝ} {ξ γ : ℝ}

theorem conditional_edited_mark_source (g : Ξ → FiniteMeasure ℝ) (U : MapPath)
    (u : Ξ → Paths.Field (Sample a)) (hξ : 0 < ξ) (ha : OrdConnected A)
    (hb : Bornology.IsBounded A)
    (strong : ∀ᵐ x ∂Q, MarkedPath (driver a)
      (.regularized ξ hξ A ha (fun _ => hb) (fun h => False.elim (a.property.2.ne h)))
      γ (g x) (fun t ω => U (g x) (record a ω) t) (u x))
    (W : Ξ → Window a) (T : Ξ → Input → Input) (C : Ξ → Set Input) (w : Ξ → Input → ℝ)
    (input : ∀ᵐ x ∂Q, Measurable (T x) ∧
      (∀ t, Measurable[rawCounts t,rawCounts t] (T x)) ∧
      Edit (W x) (T x) (C x) (w x) ∧ Dominated a (T x)) :
    ∀ᵐ x ∂Q, EditedEquation (W x) (T x) (C x) (w x) A ξ γ (g x) U (u x) := by
  filter_upwards [strong,input] with x h k
  exact edited_mark_source _ _ _ hξ ha hb h k.1 k.2.1 k.2.2.1 (dominated_ac k.2.2.2)

theorem fresh (Q : Measure Ξ) [IsProbabilityMeasure Q] (a : Index) :
    ProbabilityTheory.IndepFun (Prod.fst : Ξ × Sample a → Ξ)
      (fun p => N a p.2) (Q.prod (probLaw a)) ∧
    (Q.prod (probLaw a)).map (fun p => N a p.2) = law a := by
  constructor
  · exact (ProbabilityTheory.indepFun_prod measurable_id (N_meas a))
  · change (Q.prod (probLaw a)).map (N a ∘ Prod.snd) = law a
    rw [← Measure.map_map (N_meas a) measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul,(N_preserving a).map_eq]

#print axioms conditional_edited_mark_source
#print axioms fresh
end DS5.Config

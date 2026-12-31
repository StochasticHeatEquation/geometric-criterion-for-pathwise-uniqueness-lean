import Unified.Theory14.SourceDisjoint

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {δ : Measure Point} [SigmaFinite δ]

theorem cloud_standard : StandardBorelSpace Cloud := by
  have hp : StandardBorelSpace Point := by infer_instance
  have hr : StandardBorelSpace Row := StandardBorelSpace.prod
  exact StandardBorelSpace.pi_countable

theorem measurable_rain : Measurable rain :=
  Measure.measurable_of_measurable_coe rain rain_meas

/-- The statement concerns the actual mass, not an integer-valued version. -/
theorem rain_law {B : Set Point} (mb : MeasurableSet B) (fb : δ B ≠ ∞) :
    (cloudLaw δ).map (fun ω => rain ω B) =
      (poissonMeasure (δ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  let A : Patch δ := ⟨B,mb,fb⟩
  rw [Measure.map_congr (tally_version A)]
  exact (Measure.map_map hit_embedding.measurable (tally_meas A)).symm.trans
    (congrArg (fun μ : Measure ℕ => μ.map (fun n : ℕ => (n : ℝ≥0∞))) (tally_law A))

theorem rain_independent {ι : Type} [Fintype ι] (B : ι → Set Point)
    (mb : ∀ j, MeasurableSet (B j)) (fb : ∀ j, δ (B j) ≠ ∞)
    (hd : Pairwise (fun j k => Disjoint (B j) (B k))) :
    iIndepFun (fun j ω => rain ω (B j)) (cloudLaw δ) := by
  let A : ι → Patch δ := fun j => ⟨B j,mb j,fb j⟩
  apply ((tally_independent A hd).comp (fun _ n => (n : ℝ≥0∞))
    (fun _ => hit_embedding.measurable)).congr
  intro j
  filter_upwards [tally_version (A j)] with ω he using he.symm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Cloud}

omit [IsProbabilityMeasure P] in
theorem pull_map (hx : MeasurePreserving x P (cloudLaw δ)) {E : Type}
    [MeasurableSpace E] {g : Cloud → E} (hg : Measurable g) :
    P.map (fun ω => g (x ω)) = (cloudLaw δ).map g := by
  exact (Measure.map_map hg hx.measurable).symm.trans
    (congrArg (fun μ : Measure Cloud => μ.map g) hx.map_eq)

theorem pull_independent (hx : MeasurePreserving x P (cloudLaw δ))
    {ι : Type} [Fintype ι] (B : ι → Set Point)
    (mb : ∀ j, MeasurableSet (B j)) (fb : ∀ j, δ (B j) ≠ ∞)
    (hd : Pairwise (fun j k => Disjoint (B j) (B k))) :
    iIndepFun (fun j ω => rain (x ω) (B j)) P := by
  have hm (j : ι) := rain_meas (B j) (mb j)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => ((hm j).comp hx.measurable).aemeasurable)).mpr
  have hv : Measurable (fun c : Cloud => fun j => rain c (B j)) :=
    measurable_pi_iff.mpr hm
  simp only [Function.comp_def]
  rw [pull_map hx hv,(rain_independent B mb fb hd).map_fun_eq_pi_map
    (fun j => (hm j).aemeasurable)]
  exact congrArg Measure.pi (funext fun j => (pull_map hx (hm j)).symm)

end Unified.Theory14.Source

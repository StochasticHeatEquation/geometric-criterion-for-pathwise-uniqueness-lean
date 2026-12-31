import Unified.Theory14.SourceSingle

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

/-- A finite product of uncompleted standard Borel sources, including
the empty product. No coordinate is sampled outside the lattice. -/
abbrev Space (D : Finset ℤ) := ↥D → Cloud

theorem space_standard (D : Finset ℤ) : StandardBorelSpace (Space D) := by
  have : StandardBorelSpace Cloud := cloud_standard
  exact StandardBorelSpace.pi_countable

def law (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] : Measure (Space D) :=
  Measure.pi fun _ : ↥D => cloudLaw δ

instance law_prob (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] :
    IsProbabilityMeasure (law D δ) := by
  unfold law
  infer_instance

def noise (D : Finset ℤ) (i : ℤ) (ω : Space D) : Measure Raw :=
  if h : i ∈ D then rain (ω ⟨i,h⟩) else 0

variable {D : Finset ℤ} {δ : Measure Raw} [SigmaFinite δ]

theorem on_site (i : ↥D) : noise D i.val = fun ω => rain (ω i) := by
  funext ω
  simp [noise,i.property]

theorem off_site (i : ℤ) (hi : i ∉ D) : noise D i = fun _ => 0 := by
  funext ω
  simp [noise,hi]

theorem site_meas (i : ↥D) : Measurable (noise D i.val) := by
  rw [on_site i]
  exact measurable_rain.comp (measurable_pi_apply i)

theorem project (δ : Measure Raw) [SigmaFinite δ] (i : ↥D) :
    MeasurePreserving (fun ω : Space D => ω i) (law D δ) (cloudLaw δ) :=
  measurePreserving_eval (fun _ : ↥D => cloudLaw δ) i

theorem site_law (i : ↥D) (B : Set Raw) (mb : MeasurableSet B) (fb : δ B ≠ ∞) :
    (law D δ).map (fun ω => noise D i.val ω B) =
      (poissonMeasure (δ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := by
  rw [on_site i]
  exact (pull_map (project δ i) (rain_meas B mb)).trans (rain_law mb fb)

theorem site_increments (i : ↥D) (n : ℕ) (B : Fin n → Set Raw)
    (mb : ∀ j, MeasurableSet (B j)) (fb : ∀ j, δ (B j) ≠ ∞)
    (hd : Pairwise (fun j k => Disjoint (B j) (B k))) :
    iIndepFun (fun j ω => noise D i.val ω (B j)) (law D δ) := by
  rw [on_site i]
  exact pull_independent (project δ i) B mb fb hd

theorem sites (D : Finset ℤ) (δ : Measure Raw) [SigmaFinite δ] :
    iIndepFun (fun i : ↥D => noise D i.val) (law D δ) := by
  have he : (fun i : ↥D => noise D i.val) = fun i ω => rain (ω i) := funext on_site
  rw [he]
  exact iIndepFun_pi (μ := fun _ : ↥D => cloudLaw δ) (X := fun _ => rain)
    (fun _ => measurable_rain.aemeasurable)

variable (L : Model D) (T : ℝ≥0)

/-- The direct construction uses the positive-axis intensity. -/
theorem direct : SitePRM (law D (siteIntensity L T)) L T (noise D) :=
  ⟨site_meas,site_law,site_increments,sites _ _⟩

instance full_sigma (L : Model D) (T : ℝ≥0) : SigmaFinite (fullIntensity L T) := by
  unfold fullIntensity
  infer_instance

/-- An alternative construction samples the entire threshold line,
as required for the raw input of the full-axis compensator. -/
theorem axis : AxisPRM (law D (fullIntensity L T)) L T (noise D) :=
  ⟨site_meas,site_law,site_increments,sites _ _⟩

/-- Same driver as in axis, restricted pathwise to positive thresholds. -/
theorem restricted : SitePRM (law D (fullIntensity L T)) L T (positive (noise D)) :=
  (axis L T).toSite

theorem exists_drivers :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : ℤ → Ω → Measure Raw),
      AxisPRM P L T N ∧ SitePRM P L T (positive N) :=
  ⟨Space D,inferInstance,space_standard D,law D (fullIntensity L T),inferInstance,
    noise D,axis L T,restricted L T⟩

end Unified.Theory14.Source

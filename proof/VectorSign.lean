import WhiteCorrelation
import VectorCells

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem gaussian_from_masses (W : WhiteNoise P F)
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {b c : sites n → ℝ} (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    ∃ (X Y J K : ℝ≥0 → Ω → sites n → ℝ),
      (∀ t : ℝ, 0 ≤ t → SiteEquation W (sitesMeasure b + sitesMeasure c) t ξ γ X J) ∧
      (∀ t : ℝ, 0 ≤ t → SiteEquation W (sitesMeasure b) t ξ γ Y K) ∧
      (∀ᵐ ω ∂P, ∀ i, X 0 ω i = (b i+c i)/(1/n) ∧ Y 0 ω i = b i/(1/n)) ∧
      (∀ᵐ ω ∂P, ∀ t, ∀ i, 0 ≤ Y t ω i ∧ Y t ω i ≤ X t ω i) ∧
      ∀ (t : ℝ≥0) (g : sites n → ℝ), (∀ i, 0 ≤ g i) →
        ∀ φ : State (sites n) → ℝ, Measurable φ → Antitone φ →
        (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) →
          Integrable (fun ω => meshDiff g (X t ω) (Y t ω) * φ (Y t ω)) P ∧
          (∫ ω, meshDiff g (X t ω) (Y t ω) * φ (Y t ω) ∂P) ≤
            (∑ i, c i * (semigroup n t *ᵥ g) i) * ∫ ω, φ (Y t ω) ∂P := by
  have := sites_finite b
  have := sites_finite c
  obtain ⟨X,Y,J,K,hx,hy,hs,ho,_⟩ := white_pair W hn hξ hg hg' hb hc
  refine ⟨X,Y,J,K,hx,hy,?_,ho,?_⟩
  · filter_upwards [site_initial le_rfl hg (hx 0 le_rfl),site_initial le_rfl hg (hy 0 le_rfl)]
      with ω x y i
    exact ⟨(x i).2.trans (hs i).1,(y i).2.trans (hs i).2⟩
  · rintro t g hp φ hf hd ⟨C,hC⟩
    simpa only [massPair,sites_read hn hc] using white_covariance hn hξ hg hg' hx hy t g hp hf hd hC

abbrev SiteRecord (n : ℕ) := sites n → ℝ≥0 → ℝ

def finiteWhite (W : WhiteNoise P F) (M : Model (sites n)) (ω : Ω) : SiteRecord n :=
  fun i s => Real.sqrt 2 * W.value ((spatial M i).rectangle 0 s) ω

theorem finiteWhite_measurable (W : WhiteNoise P F) (M : Model (sites n)) :
    Measurable (finiteWhite W M) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_const.mul (W.measurable _)

theorem white_representation {μ : Measure ℝ} [IsFiniteMeasure μ]
    {X J : ℝ≥0 → Ω → sites n → ℝ}
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J) :
    ∃ f : SiteRecord n → ℝ≥0 → State (sites n), Measurable f ∧
      (∀ t i, ∀ r r' : SiteRecord n, (∀ j s, s ≤ t → r j s = r' j s) → f r t i = f r' t i) ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = f (finiteWhite W (whiteModel hn hξ hg hg') ω) t := by
  let M := whiteModel hn hξ hg hg'
  choose g mg eg using fun (t : ℝ≥0) (i : sites n) => site_record hn hξ hg hg' h t i
  let trim (t : ℝ≥0) (r : SiteRecord n) : WhiteRecord n t :=
    fun j s => r j s / Real.sqrt 2
  have mtrim (t) : Measurable (trim t) := by unfold trim; fun_prop
  have he (t : ℝ≥0) (ω : Ω) : trim t (finiteWhite W M ω) = cellRecord W M t ω := by
    ext j s
    exact mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)
  let z (k : ℕ) (t : ℝ≥0) := meshTime k (meshFloor k t)
  let f (r : SiteRecord n) (t : ℝ≥0) (i : sites n) :=
    limsup (fun k => g (z k t) i (trim (z k t) r)) atTop
  refine ⟨f,?_,?_,?_⟩
  · exact Measurable.of_eval fun t => Measurable.of_eval fun i => Measurable.limsup
      fun k => (mg (z k t) i).comp (mtrim _)
  · intro t i r r' a
    have e (k) : trim (z k t) r = trim (z k t) r' := by
      ext j s
      simp only [trim,a j s (s.property.trans (mesh_bracket k t).1)]
    simp only [f,e]
  · have hh (k j : ℕ) : ∀ᵐ ω ∂P, ∀ i, X (meshTime k j) ω i =
        g (meshTime k j) i (cellRecord W M (meshTime k j) ω) :=
      ae_all_iff.mpr (eg (meshTime k j))
    filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (hh k)] with ω hw t
    ext i
    have hl := (((h 0 le_rfl).cont ω i).tendsto t).comp (mesh_limits t).1
    exact (hl.congr (fun k => by
      change X (z k t) ω i = g (z k t) i (trim (z k t) (finiteWhite W M ω))
      rw [he]
      exact hw _ _ _)).limsup_eq.symm

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.gaussian_from_masses
#print axioms Unified.Theory12.DC30.gaussian_from_masses
#check Unified.Theory12.DC30.white_representation
#print axioms Unified.Theory12.DC30.white_representation

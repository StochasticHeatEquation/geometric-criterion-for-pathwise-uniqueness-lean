import Unified.Local16.BiasedHitLowMassActual14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Strong
open G23.JointLaw (Joint)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {E : Type} [MeasurableSpace E]
    {ρ : Measure E} [IsProbabilityMeasure ρ] {K : Laws E} [IsMarkovKernel K]
    {f : Reader E} {sol : Family E} {B : Set ℝ} {ζ : ℝ}

/-- The literal ordinary terminal marginal of the B106 joint law, as in
Occupation.Fval. The path belongs to the law on the original driver. -/
def marginalTerminal (Q : State → ProbabilityMeasure (Joint E)) (t : ℝ≥0) (μ : State) : Measure State :=
  (Q μ : Measure (Joint E)).map (fun z => z.1.val t)

def marginalF (Q : State → ProbabilityMeasure (Joint E)) (t : ℝ≥0) (ζ : ℝ) (B : Set ℝ)
    (μ : State) := ∫ ν, stateLaplace B ζ ν ∂marginalTerminal Q t μ

theorem readerF_eq_terminal (hf : RepresentsFamily sol ρ K f)
    (Q : State → ProbabilityMeasure (Joint E)) (hQ : ∀ μ, sol μ (Q μ))
    (hB : MeasurableSet B) (ζ : ℝ) (t : ℝ≥0) (μ : State) :
    readerF ρ f B ζ t μ = marginalF Q t ζ B μ := by
  have hs : Swapped sol μ ((Q μ : Measure (Joint E)).map Prod.swap) := ⟨Q μ,hQ μ,rfl⟩
  have h1 := hf.unique μ _ hs
  have h2 := hf.unique μ _ (hf.law μ)
  have he := h1.trans h2.symm
  let V : E × Cad → State := fun z => z.2.val t
  let U : Joint E → State := fun z => z.1.val t
  have hm : Measurable (fun z : Cad => z.val t) := (measurable_pi_apply t).comp measurable_subtypeVal
  have hV : Measurable V := hm.comp measurable_snd
  have hA : Measurable (fun z : E => (z,f (μ,z))) :=
    measurable_id.prodMk (hf.measurable.comp measurable_prodMk_left)
  have hMap : marginalTerminal Q t μ = ρ.map (fun z => (f (μ,z)).val t) := by
    change (Q μ : Measure (Joint E)).map U = _
    calc
      _ = ((Q μ : Measure (Joint E)).map Prod.swap).map V := by
        rw [Measure.map_map hV measurable_swap]
        rfl
      _ = (ρ.map (fun z => (z,f (μ,z)))).map V := by rw [he]
      _ = _ := by rw [Measure.map_map hV hA]; rfl
  rw [marginalF,hMap]
  unfold readerF
  symm
  exact integral_map (show Measurable (fun z : E => (f (μ,z)).val t) from
    hm.comp (hf.measurable.comp measurable_prodMk_left)).aemeasurable
    (stateLaplace_meas hB ζ).aestronglyMeasurable

def detGap (u l : State) : State := ⟨u.toMeasure-l.toMeasure,inferInstance⟩

theorem detGap_add (u l : State) (h : l.toMeasure ≤ u.toMeasure) : l+detGap u l = u := by
  apply FiniteMeasure.toMeasure_injective
  change l.toMeasure+(u.toMeasure-l.toMeasure) = u.toMeasure
  rw [add_comm,Measure.sub_add_cancel_of_le h]

theorem detGap_mass (u l : State) (h : l.toMeasure ≤ u.toMeasure) :
    (detGap u l : Measure ℝ).real univ = (u.mass:ℝ)-(l.mass:ℝ) := by
  have hm : 0 ≤ (u.mass:ℝ)-(l.mass:ℝ) := by
    apply sub_nonneg.mpr
    apply NNReal.coe_le_coe.mpr
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
    exact h univ
  change ((u.toMeasure-l.toMeasure) univ).toReal = _
  rw [gap_total u l h,ENNReal.toReal_ofReal hm]

/-- Eliminate the reader-side conditional interface if the same original
short-Laplace bound is supplied for any actual joint regularization family
and its ordinary marginal terminal law. -/
theorem short_grid_from_marginal (Q : State → ProbabilityMeasure (Joint E))
    (hQ : ∀ μ, sol μ (Q μ)) (hB : MeasurableSet B) {n : ℕ} (v : Fin n → ℝ≥0)
    (T : ℝ≥0) (ζ C err massExp : ℝ)
    (hShort : ∀ (i : Fin n) (l inc : State),
      marginalF Q (T-v i) ζ B l - marginalF Q (T-v i) ζ B (l+inc) ≤
        marginalF Q (T-v i) ζ B l *
          (C * (((T-v i : ℝ≥0):ℝ)^(-massExp)) * inc.toMeasure.real univ + err)) :
    ShortLaplaceGrid sol v T B ζ C err massExp := by
  intro ρ hρ K hK f hf i l u hu
  have h := hShort i l (detGap u l)
  rw [detGap_add u l hu,detGap_mass u l hu] at h
  unfold readerDelta
  rw [readerF_eq_terminal hf Q hQ hB ζ (T-v i) l,readerF_eq_terminal hf Q hQ hB ζ (T-v i) u]
  exact h

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.readerF_eq_terminal
#print axioms SHEG14.FirstHit.short_grid_from_marginal

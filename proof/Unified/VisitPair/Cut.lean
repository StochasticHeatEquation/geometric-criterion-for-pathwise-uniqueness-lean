import Unified.VisitPair.Reweight
import Unified.Local18.OrderedHeat

/- Restart on an independent future record.  We compare only the measurable
ball readings when transferring the almost sure order through the product. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local18.Focus

abbrev Starts := State × State
def past {Ω : Type*} (X Y : Paths.Process Ω) (s : ℝ≥0) (ω : Ω) : Starts := (X s ω,Y s ω)
def restrictGap (B : Set ℝ) (p : Starts) : State :=
  ⟨(variationState p.1 p.2).toMeasure.restrict B, inferInstance⟩
def intermediate (B : Set ℝ) (p : Starts) := p.2 + restrictGap B p

theorem meas_mid {B : Set ℝ} (hb : MeasurableSet B) : Measurable (intermediate B) := by
  have hv : Measurable (fun p : Starts => variationState p.1 p.2) :=
    variationMeas measurable_fst measurable_snd
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro T hT
  change Measurable (fun p : Starts => (p.2.toMeasure +
    (variationState p.1 p.2).toMeasure.restrict B) T)
  simp only [add_apply,Measure.restrict_apply hT]
  exact ((Measure.measurable_coe hT).comp measurable_snd.subtypeVal).add
    ((Measure.measurable_coe (hT.inter hb)).comp hv.subtypeVal)

theorem mid_bounds (B : Set ℝ) (p : Starts) (ho : p.2.toMeasure ≤ p.1.toMeasure) :
    p.2.toMeasure ≤ (intermediate B p).toMeasure ∧
    (intermediate B p).toMeasure ≤ p.1.toMeasure := by
  change p.2.toMeasure ≤ p.2.toMeasure + (variationState p.1 p.2).toMeasure.restrict B ∧
    p.2.toMeasure + (variationState p.1 p.2).toMeasure.restrict B ≤ p.1.toMeasure
  refine ⟨Measure.le_add_right le_rfl,?_⟩
  refine (add_le_add (le_refl _) Measure.restrict_le_self).trans_eq ?_
  rw [add_comm]
  exact (Local18.ordered_sum ho).symm

theorem gap_start (B : Set ℝ) (p : Starts) (ho : p.2.toMeasure ≤ p.1.toMeasure) :
    total (restrictGap B p) = diff B p.1 p.2 := by
  have he : variationState p.1 p.2 = delta p.1 p.2 := Local18.variation_of_sum (delta_eq ho)
  rw [diff_eq ho]
  change (((variationState p.1 p.2).toMeasure.restrict B) univ).toReal =
    ((delta p.1 p.2).toMeasure B).toReal
  rw [he, Measure.restrict_apply_univ]

theorem gap_carried {B : Set ℝ} (hb : MeasurableSet B) (p : Starts) :
    (restrictGap B p).toMeasure Bᶜ = 0 := by
  change (variationState p.1 p.2).toMeasure.restrict B Bᶜ = 0
  rw [Measure.restrict_apply hb.compl, compl_inter_self, measure_empty]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
  {s t : ℝ≥0} {X Y : Paths.Process Ω} {N : Ω → D} {f : State × D → State}

structure Cut (P : Measure Ω) (ρ : Measure D) (X Y : Paths.Process Ω)
    (s t : ℝ≥0) (N : Ω → D) (f : State × D → State) : Prop where
  read : Measurable f
  mpast : Measurable (past X Y s)
  noise : Measurable N
  joint : P.map (fun ω => (past X Y s ω,N ω)) = (P.map (past X Y s)).prod ρ
  ordered : ∀ U V : State, U.toMeasure ≤ V.toMeasure →
    ∀ᵐ i ∂ρ, (f (U,i)).toMeasure ≤ (f (V,i)).toMeasure
  upper : ∀ᵐ ω ∂P, X t ω = f (X s ω,N ω)
  lower : ∀ᵐ ω ∂P, Y t ω = f (Y s ω,N ω)

omit [IsProbabilityMeasure P] in
theorem Cut.split (r : Cut P ρ X Y s t N f) :
    P.map (fun ω => (past X Y s ω,N ω)) = (P.prod ρ).map (Prod.map (past X Y s) id) := by
  rw [r.joint, ← Measure.map_prod_map _ _ r.mpast measurable_id, Measure.map_id]

theorem Cut.integrate (r : Cut P ρ X Y s t N f) {k : Starts × D → ℝ}
    (mk : Measurable k) (ik : Integrable (fun ω => k (past X Y s ω,N ω)) P)
    {g : Ω → ℝ} (ig : Integrable g P)
    (hg : ∀ᵐ ω ∂P, g ω ≤ ∫ i, k (past X Y s ω,i) ∂ρ) :
    (∫ ω, g ω ∂P) ≤ ∫ ω, k (past X Y s ω,N ω) ∂P := by
  have ma := (r.mpast.prodMk r.noise).aemeasurable (μ:=P)
  have mb := (r.mpast.prodMap (show Measurable (id : D → D) from measurable_id)).aemeasurable (μ:=P.prod ρ)
  have h : Integrable k (P.map (fun ω => (past X Y s ω,N ω))) :=
    (integrable_map_measure mk.aestronglyMeasurable ma).mpr ik
  rw [r.split,integrable_map_measure mk.aestronglyMeasurable mb] at h
  change Integrable (fun x : Ω × D => k (Prod.map (past X Y s) id x)) (P.prod ρ) at h
  have e := integral_map ma mk.aestronglyMeasurable
  rw [r.split, integral_map mb mk.aestronglyMeasurable, integral_prod _ h] at e
  exact (integral_mono_ae ig h.integral_prod_left hg).trans_eq e

omit [IsProbabilityMeasure P] in
theorem Cut.compare (r : Cut P ρ X Y s t N f) {B : Set ℝ} (hb : MeasurableSet B)
    {U V : Starts → State} (mu : Measurable U) (mv : Measurable V)
    (ho : ∀ᵐ ω ∂P, (U (past X Y s ω)).toMeasure ≤ (V (past X Y s ω)).toMeasure) :
    ∀ᵐ ω ∂P, mass B (f (U (past X Y s ω),N ω)) ≤ mass B (f (V (past X Y s ω),N ω)) := by
  let good := {a : Starts × D | mass B (f (U a.1,a.2)) ≤ mass B (f (V a.1,a.2))}
  have mg : MeasurableSet good := measurableSet_le
    ((meas_mass hb).comp (r.read.comp ((mu.comp measurable_fst).prodMk measurable_snd)))
    ((meas_mass hb).comp (r.read.comp ((mv.comp measurable_fst).prodMk measurable_snd)))
  have main : ∀ᵐ a ∂P.map (fun ω => (past X Y s ω,N ω)), a ∈ good := by
    rw [r.split]
    apply (ae_map_iff (r.mpast.prodMap measurable_id).aemeasurable mg).mpr
    apply (Measure.ae_prod_iff_ae_ae (mg.preimage (r.mpast.prodMap measurable_id))).mpr
    filter_upwards [ho] with ω hw
    filter_upwards [r.ordered _ _ hw] with i hi
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (hi B)
  exact (ae_map_iff (r.mpast.prodMk r.noise).aemeasurable mg).mp main

end Unified.VisitPair

import K3StableReader
import K3Pair
import K3Elapsed
open Unified.Theory10
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Cut
open White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem stable_terminal_pair {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d → ∀ hd : 0 < δ,
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : MarkedPRM a P F) (r : ℝ≥0),
      let V := shiftedD D r
      let B := remove a 0 δ hd f.continuous sf hf
      let Q := P[|absent V B]
      ∀ {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ)
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, LocalSolution D γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, g i ω ∈ A ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i, Measurable (Function.uncurry (U i)) ∧
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q, IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) (completedLaw Q) ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂completedLaw Q) < ε := by


  filter_upwards [Pair.terminal_restricted hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ hd Ω m P _ F _ _ D r V B Q ι _ b g μ X u sol mg ag
  subst d
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  have le : m ≤ ambient Q := fun S hS => (show MeasurableSet S from hS).nullMeasurableSet
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact ⟨(ha _ hw.1).1,(ha _ hw.1).2.1,hw.2⟩
  have mg₀ (i) : Measurable (Function.uncurry (g i)) :=
    (mg i).mono (MeasurableSpace.prod_mono (F.le r) le_rfl) le_rfl
  choose U η hm me hn rep iu eqn using fun i =>
    stable_reader (sol i) r δ hd b sf hf (mg₀ i) (hg i)
  let Y : Fin 2 → Ω → Source := fun i ω p => U i ω p
  have my (i) : Measurable (Function.uncurry (Y i)) :=
    NNReal.continuous_coe.measurable.comp (hm i)
  have raw (i) : ∀ᵐ ω ∂Q,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ Y i ω (t,x)) ∧
      Integrable (sink γ f (Y i ω)) slab := by
    filter_upwards [iu i] with ω hi
    exact ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => NNReal.coe_nonneg _,
      source_integrable ⟨lt_of_lt_of_le (one_div_pos.mpr (lt_trans zero_lt_one a.property.1)) hl,hg'⟩ sf ((my i).comp (measurable_const.prodMk measurable_id))
        (fun _ => NNReal.coe_nonneg _) hi⟩
  have mg' (i) : Measurable[((later F r) 0).prod (borel ℝ)] (Function.uncurry (g i)) := by
    rw [White.later,Unified.Shift.const,add_zero]
    exact mg i
  have hu (i) : Paths.PredictableField (later F r).predictable (after r (u i)) :=
    Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) (sol i).paths.predictable
  have rc : (usual (later F r) Q).IsRightContinuous := by infer_instance
  have app := @H (NullMeasurableSpace Ω Q) _ (completedLaw Q) _ (usual (later F r) Q)
    (usual_complete (later F r) Q) rc B.carrierᶜ (complete_driver V B) ι _ b g (rate f δ)
    (fun i => after r (u i)) η Y
    (fun i => Measurable.mono (hu i) (MeasurableSpace.prod_mono (pred_usual (later F r) Q) le_rfl) le_rfl)
    (fun i => (mg' i).mono (MeasurableSpace.prod_mono (original_le (later F r) Q 0) le_rfl) le_rfl)
    (fun i => hq.ae_le ((ag i).mono fun _ h => h.1))
    (fun s w y => by unfold rate; split; exact div_nonneg (hf y) δ.coe_nonneg; exact le_rfl)
    (fun i T _ => stable_strip hd sf hf ((Unified.Shift.jump_of_solution (sol i)).restart
      (τ:=fun _ => r) (isStoppingTime_const F r)) (hg i) T)
    (fun i t ht => (me i t ht).mono (MeasurableSpace.prod_mono le le_rfl) le_rfl)
    hn (fun i => (my i).mono (MeasurableSpace.prod_mono le le_rfl) le_rfl) raw eqn
  exact ⟨U,fun i => ⟨hm i,rep i,app i⟩⟩
#print axioms stable_terminal_pair
end SHEUnified.K3.Cut
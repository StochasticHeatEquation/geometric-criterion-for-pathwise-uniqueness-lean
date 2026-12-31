import K3PastPair
import K3StableTerminal
import K3UniformGaussian


open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem terminal_pair_past (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      (Q : Measure Ω) [IsProbabilityMeasure Q] [(later F r).IsComplete Q]
      (Z : WhiteNoise Q (later F r))
      (_ : Q ≪ P) (_ : P ≪ Q)
      (_ : Z.value = Theory05.Walsh.Noise.value (Unified.Shift.white W r) (control f δ))
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (μ : FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω) (η : Fin 2 → ℝ → Ω → ℝ → ℝ)
      (sol : ∀ i, Gaussian.Solution W γ μ (X i) (u i))
      (hu : ∀ i, Paths.PredictableField (later F r).predictable (after r (u i))),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂Q, (∫⁻ p, Clock.power (after r (u i)) (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂Q, clock 2 0 T (Conv.integrand T γ (after r (u i))) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred (hu i) T γ) hf M ∧
          (∀ᵐ w ∂Q, AbsorbedAt T γ (g i w) c (after r (u i)) w (M T w)))) →
      (∀ i, (∀ t > 0, Measurable (Function.uncurry (η i t)))) →
      (∀ i, (∀ t : ℝ, 0 < t → ∀ x, ∃ (hL : ∀ᵐ w ∂Q, clock 2 0 t.toNNReal (pole t.toNNReal x γ (after r (u i))) w ≠ ∞)
        (L : ℝ≥0 → Ω → ℝ),
          Walsh Z b (pole_pred (hu i) t.toNNReal x γ) hL L ∧
          (fun w => η i t w x) =ᵐ[Q] L t.toNNReal)) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i, Measurable (Function.uncurry (U i)) ∧
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q[|B₀], IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) (Q[|B₀]) ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q[|B₀]) < ε := by

  filter_upwards [self_mem_nhdsWithin,OnPast.terminal_white hl hg' hf sf ha hc x₀ x₁ he]
    with d hd H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g c μ X u η sol hu mg ag B₀ mb pb mem cn hs me hn
  subst d
  have pos : 0 < δ := NNReal.coe_pos.mp hd
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact hw
  choose U hm rep iu eqn using fun i => tilted_reader (sol i) r δ pos b sf hq hp Z hv
    (hg i) (η i) (fun t ht x => by
      obtain ⟨l,L,j,hL⟩ := hn i t ht x
      exact ⟨_,l,L,j,hL⟩)
  let Y : Fin 2 → Ω → Source := fun i ω p => U i ω p
  have my (i) : Measurable (Function.uncurry (Y i)) :=
    NNReal.continuous_coe.measurable.comp (hm i)
  have raw (i) : ∀ᵐ ω ∂Q,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ Y i ω (t,x)) ∧
      Integrable (sink γ f (Y i ω)) slab := by
    filter_upwards [iu i] with ω hi
    exact ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => NNReal.coe_nonneg _,
      source_integrable ⟨by linarith,hg'⟩ sf ((my i).comp (measurable_const.prodMk measurable_id))
        (fun _ => NNReal.coe_nonneg _) hi⟩
  have mg' (i) : Measurable[((later F r) 0).prod (borel ℝ)] (Function.uncurry (g i)) := by
    rw [later,Unified.Shift.const,add_zero]
    exact mg i
  have me₀ : MeasurableSet[(White.later F r) 0] B₀ := by
    rwa [White.later,Unified.Shift.const,add_zero]
  have app := H Q (later F r) Z b g c (fun i => after r (u i)) η Y hu mg'
    (fun i => hq.ae_le ((ag i).mono fun _ h => ⟨h.1,h.2.1⟩))
    B₀ me₀ pb
    (fun i => by
      have hcond : Q[|B₀] ≪ Q := cond_absolutelyContinuous
      have hmem := ae_cond_mem (μ:=Q) (F.le _ _ mb)
      have h := hcond.ae_le (hq.ae_le (mem i))
      filter_upwards [h,hmem] with w hw hy using hw hy) cn hs me hn my raw eqn
  refine ⟨U,fun i => ⟨hm i,?_,app i⟩⟩
  have er := rep i 1 ⟨zero_lt_one,le_rfl⟩
  rw [mul_one,← NNReal.coe_add,Real.toNNReal_coe] at er
  exact er

#print axioms terminal_pair_past
end SHEUnified.K3.White

open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem terminal_from_strip_past (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      (Q : Measure Ω) [IsProbabilityMeasure Q] [(later F r).IsComplete Q]
      (Z : WhiteNoise Q (later F r))
      (_ : Q ≪ P) (_ : P ≪ Q)
      (_ : Z.value = Theory05.Walsh.Noise.value (Unified.Shift.white W r) (control f δ))
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
      (μ : FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ μ (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
      (∀ s w y, 0 ≤ c s w y) →
      (∀ i, (∀ T : ℝ≥0, 0 < T →
        (∀ᵐ w ∂Q, (∫⁻ p, Clock.power (after r (u i)) (2*γ) w p ∂Clock.spaceTime T) ≠ ∞) ∧
        ∃ (hf : ∀ᵐ w ∂Q, clock 2 0 T (Conv.integrand T γ (after r (u i))) w ≠ ∞) (M : ℝ≥0 → Ω → Conv.Space),
          Walsh Z Conv.basis (Conv.integrand_pred (Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) (sol i).paths.predictable) T γ) hf M ∧
          (∀ᵐ w ∂Q, AbsorbedAt T γ (g i w) c (after r (u i)) w (M T w)))) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i, Measurable (Function.uncurry (U i)) ∧
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q[|B₀], IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) (Q[|B₀]) ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q[|B₀]) < ε := by

  filter_upwards [terminal_pair_past hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g c μ X u sol mg ag B₀ mb pb mem cn hs
  have hu (i) : Paths.PredictableField (later F r).predictable (after r (u i)) :=
    Unified.Shift.field (τ:=fun _ => r) (isStoppingTime_const F r) (sol i).paths.predictable
  have mg' (i) : Measurable (Function.uncurry (g i)) :=
    (mg i).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact hw
  choose η me hn using fun i => all_noise (sol i) r δ b sf hq Z hv (mg' i) (hg i) (hu i)
  exact H δ hδ P F W r Q Z hq hp hv b g c μ X u η sol hu mg ag B₀ mb pb mem cn hs me hn

#print axioms terminal_from_strip_past
end SHEUnified.K3.White


open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.White
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}

theorem any_gaussian_past (hl : 1/2 ≤ γ) (hg' : γ < 1)
    (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ mass128 a ≤ M)
    (hc : localCompact A) (x₀ x₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),

    ∀ (δ : ℝ≥0), (δ:ℝ) = d →
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (W : WhiteNoise P F) (r : ℝ≥0)
      (Q : Measure Ω) [IsProbabilityMeasure Q] [(later F r).IsComplete Q]
      (Z : WhiteNoise Q (later F r))
      (_ : Q ≪ P) (_ : P ≪ Q)
      (_ : Z.value = Theory05.Walsh.Noise.value (Unified.Shift.white W r) (control f δ))
      {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
      (g : Fin 2 → Ω → ℝ → ℝ) 
      (μ : Fin 2 → FiniteMeasure ℝ) (X : Fin 2 → Paths.Process Ω)
      (u : Fin 2 → Paths.Field Ω)
      (sol : ∀ i, Gaussian.Solution W γ (μ i) (X i) (u i)),
      (∀ i, Measurable[(F r).prod (borel ℝ)] (Function.uncurry (g i))) →
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i, Measurable (Function.uncurry (U i)) ∧
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂Q[|B₀], IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) (Q[|B₀]) ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂Q[|B₀]) < ε := by
  filter_upwards [terminal_from_strip_past hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ Ω m P _ F _ _ W r Q _ _ Z hq hp hv ι _ b g μ X u sol mg ag B₀ mb pb mem
  have single (j : Fin 2) := H δ hδ P F W r Q Z hq hp hv b (fun _ => g j) (White.rate f δ)
    (μ j) (fun _ => X j) (fun _ => u j) (fun _ => sol j) (fun _ => mg j) (fun _ => ag j) B₀ mb pb (fun _ => mem j)
    (by
      intro s w y
      unfold White.rate
      split
      · exact div_nonneg (hf y) δ.coe_nonneg
      exact le_rfl)
  have donePair (j : Fin 2) := single j (by
    intro _ T hT
    have h := fixed_evolution (τ:=fun _ => r) (isStoppingTime_const F r) (rectangle W r) (sol j)
    obtain ⟨M₀,hM,hR⟩ := h.mild T
    have hu := h.paths.predictable
    obtain ⟨J,hJ,hpair⟩ := transfer (Unified.Shift.white W r) Z Conv.basis f.continuous sf hq hv
      (Conv.integrand_pred hu T γ) (h.conv_clock T) hM
    refine ⟨?_,_,J,hJ,?_⟩
    · filter_upwards [h.global_clock.filter_mono hq.ae_le] with w hw
      exact (hw T).ne
    filter_upwards [hR.filter_mono hq.ae_le,hpair,(ag j).filter_mono hq.ae_le] with w hw hJw hg
    obtain ⟨hi,heq⟩ := hJw T
    have hs := coord hu f δ T w γ hi
    have hw' := hw.2.2
    rw [Conv.spaceTime_eq] at hs hw'
    unfold AbsorbedAt
    rw [Conv.spaceTime_eq]
    rw [heq] at hw'
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst),hw',hs,ae_restrict_of_ae (Lp.coeFn_add (J T w) _)] with p ht ep es ea
    have pt : 0 < p.1 := ht.1

    simp only [Pi.add_apply] at ea
    change _ = HeatStart.evolve (X j r w) p.1 p.2 + _ at ep
    rw [ea,es,start_heat _ hg.1 hg.2.1 hg.2.2] at ep
    exact ep.trans (by rw [sub_eq_add_neg,add_assoc,add_comm (J T w p),Unified.Theory12.HAP.heat,if_neg pt.ne'];rfl))
  choose U hU using donePair
  exact ⟨fun j => U j 0,fun j => hU j 0⟩
#print axioms any_gaussian_past
end SHEUnified.K3.White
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

theorem stable_terminal_past {a : Index} (hl : 1/a.val ≤ γ) (hg' : γ < 1)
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
      (∀ i, ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧ (X i r ω : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (g i ω y))) →
      ∀ (B₀ : Set Ω), MeasurableSet[F r] B₀ → Q B₀ ≠ 0 →
      (∀ i, ∀ᵐ w ∂P, w ∈ B₀ → g i w ∈ A) →
    ∃ U : Fin 2 → Ω → Plane → ℝ≥0, ∀ i, Measurable (Function.uncurry (U i)) ∧
      (∀ᵐ ω ∂Q, (X i (r+δ) ω : Measure ℝ) = Paths.densityMeasure (fun y => U i ω (1,y))) ∧
      (∀ᵐ ω ∂(completedLaw Q)[|B₀], IntegrableOn (fun x => (U i ω (1,x) : ℝ) -
      Unified.Theory06.Vague.transform γ f (g i ω) x) (Icc x₀ x₁)) ∧
    Integrable (fun ω => ∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ((completedLaw Q)[|B₀]) ∧
    (∫ ω, (∫ x in Icc x₀ x₁,
      |(U i ω (1,x) : ℝ) - Unified.Theory06.Vague.transform γ f (g i ω) x|) ∂(completedLaw Q)[|B₀]) < ε := by


  filter_upwards [OnPast.terminal_restricted hl hg' hf sf ha hc x₀ x₁ he] with d H
  intro δ hδ hd Ω m P _ F _ _ D r V B Q ι _ b g μ X u sol mg ag B₀ mb pb mem
  subst d
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos V B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  have le : m ≤ ambient Q := fun S hS => (show MeasurableSet S from hS).nullMeasurableSet
  have hg (i) : ∀ᵐ ω ∂P, Integrable (g i ω) ∧ 0 ≤ᵐ[volume] g i ω ∧
      (X i r ω : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (g i ω y)) := by
    filter_upwards [ag i] with ω hw
    exact hw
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
  have me₀ : MeasurableSet[(White.later F r) 0] B₀ := by
    rwa [White.later,Unified.Shift.const,add_zero]
  have app := @H (NullMeasurableSpace Ω Q) _ (completedLaw Q) _ (usual (later F r) Q)
    (usual_complete (later F r) Q) rc B.carrierᶜ (complete_driver V B) ι _ b g (White.rate f δ)
    (fun i => after r (u i)) η Y
    (fun i => Measurable.mono (hu i) (MeasurableSpace.prod_mono (pred_usual (later F r) Q) le_rfl) le_rfl)
    (fun i => (mg' i).mono (MeasurableSpace.prod_mono (original_le (later F r) Q 0) le_rfl) le_rfl)
    (fun i => hq.ae_le ((ag i).mono fun _ h => ⟨h.1,h.2.1⟩))
    B₀ (original_le (White.later F r) Q 0 _ me₀) pb
    (fun i => by
      have hcond : (completedLaw Q)[|B₀] ≪ (completedLaw Q) := cond_absolutelyContinuous
      have hmem := ae_cond_mem (μ:=completedLaw Q) (le _ (F.le _ _ mb))
      have h := hcond.ae_le (hq.ae_le (mem i))
      filter_upwards [h,hmem] with w hw hy using hw hy)
    (fun s w y => by unfold White.rate; split; exact div_nonneg (hf y) δ.coe_nonneg; exact le_rfl)
    (fun i T _ => stable_strip hd sf hf ((Unified.Shift.jump_of_solution (sol i)).restart
      (τ:=fun _ => r) (isStoppingTime_const F r)) (hg i) T)
    (fun i t ht => (me i t ht).mono (MeasurableSpace.prod_mono le le_rfl) le_rfl)
    hn (fun i => (my i).mono (MeasurableSpace.prod_mono le le_rfl) le_rfl) raw eqn
  exact ⟨U,fun i => ⟨hm i,rep i,app i⟩⟩
#print axioms stable_terminal_past
end SHEUnified.K3.Cut
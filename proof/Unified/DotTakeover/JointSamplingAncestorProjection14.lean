import Unified.DotTakeover.JointSamplingAncestorFirst14
import Unified.Local16.AncestorProofOfC14
import Unified.ManyLog.Project

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open Unified.Local16.Ancestor14
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.DotTakeover.JointSampling
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open Exterior

/-- The exact selected ancestor threshold family yields the original
fixed-grid uniform physical rate, with its own actual C. -/
theorem selected_ancestor_grid {α γ : ℝ} (A : RootAux.Admissible α γ)
    (p : ℕ → ManyLog.Pair.{0} α γ) (hSel : SelectedAncestorRate p) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ n, (p n).m ≤ 1) ∧
    ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n/(p n).m) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, PhysicalGridBound α γ C (p n).coef N (Finset.Icc 3 N) (e n) := by
  obtain ⟨C,hC,e,he,he0,hed,hm,stage⟩ := hSel
  refine ⟨C,hC,hm,fun N => ⟨e,hed,?_⟩⟩
  filter_upwards [eventually_ge_atTop N] with n hN
  intro i hi y hy Ω ms P pr F cp rc d μ ν X Y u v hY hX
  have hi' := Finset.mem_Icc.mp hi
  let j := i-3
  have hj : j+3=i := by dsimp [j]; omega
  have hjn : j ≤ n := by dsimp [j]; omega
  have H := ((stage n).physical A N hN j hjn y hy hX hY).2
  rw [Unified.AncestorThreshold30.integralF_eq,Unified.AncestorThreshold30.integralF_eq,
    pathF_eq,pathF_eq,← Unified.Laplace30.ShortTransfer.power_eq] at H
  simpa only [Unified.AncestorThreshold30.J,Unified.AncestorThreshold30.η,
    Unified.AncestorThreshold30.duration,Unified.AncestorThreshold30.h,
    ← Unified.Laplace30.ShortTransfer.power_eq,Exterior.h,Exterior.r,terminalScale,hj] using H

/-- No moment hypothesis beyond the exact original ManyLog.Box. -/
theorem pair_box_actual {α γ C : ℝ} {p : ManyLog.Pair α γ} (hC : 0 ≤ C)
    (hBox : p.Box C) :
    (∫ x, heatKernel 64 x ∂p.base.toMeasure) ≤ C ∧
    IsProbabilityMeasure p.π₀.toMeasure ∧
    Integrable (fun x : ℝ => x^2) p.π₀.toMeasure ∧
    (∫ x, x^2 ∂p.π₀.toMeasure) ≤ C := by
  have hπ : IsProbabilityMeasure p.π₀.toMeasure := by
    constructor
    rw [← FiniteMeasure.ennreal_mass,p.π_prob,ENNReal.coe_one]
  have hpos : 0 ≤ᵐ[p.π₀.toMeasure] (fun x : ℝ => x^2) := ae_of_all _ fun x => sq_nonneg x
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x^2) p.π₀.toMeasure :=
    (continuous_id.pow 2).aestronglyMeasurable
  have hI : Integrable (fun x : ℝ => x^2) p.π₀.toMeasure :=
    ⟨hmeas,(hasFiniteIntegral_iff_ofReal hpos).mpr (hBox.2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_,hπ,hI,?_⟩
  · simpa [ManyLog.heat,zero_sub,heatKernel_neg] using hBox.1
  · rw [integral_eq_lintegral_of_nonneg_ae hpos hmeas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBox.2).trans_eq (ENNReal.toReal_ofReal hC)

/-- The selected pair's own normalized real spatial profile is exactly
the literal normalized finite-measure ratio from the ancestor theorem,
on its original mass-biased law. -/
theorem selected_piBall_eq {α γ : ℝ} (A : RootAux.Admissible α γ)
    (p : ManyLog.Pair α γ) (s y r₀ : ℝ) :
    ∀ᵐ w ∂p.Q, p.piBall s y r₀ w =
      (((gapState p.X p.Y s.toNNReal w : Measure ℝ) (Metric.ball y r₀)) /
        ((gapState p.X p.Y s.toNNReal w : Measure ℝ) univ)).toReal := by
  have hac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  filter_upwards [(p.order_all A).filter_mono hac.ae_le,(p.nonneg A).filter_mono hac.ae_le] with w ho hn
  have hm : 0 ≤ p.M s.toNNReal w := by
    rw [← p.mass_eq]; exact mul_nonneg p.m_pos.le (hn _)
  have hmass : (gapState p.X p.Y s.toNNReal w : Measure ℝ) univ =
      ENNReal.ofReal (p.M s.toNNReal w) := by
    change (((p.X s.toNNReal w : Measure ℝ)-(p.Y s.toNNReal w : Measure ℝ)) univ) = _
    exact gap_total _ _ (ho _)
  unfold ManyLog.Pair.piBall ManyLog.Ordinary.gap ManyLog.ball
  rw [← Real.ball_eq_Ioo,ENNReal.toReal_div,hmass,ENNReal.toReal_ofReal hm]
  rfl

theorem dyadic_cut_real (t : ℝ≥0) (ht : 1 ≤ t) (i : ℕ) :
    ((t:ℝ)-h i).toNNReal = t-(h i).toNNReal := by
  have hle := (hNN_le_one i).trans ht
  apply NNReal.eq
  rw [NNReal.coe_sub hle,Real.coe_toNNReal _ (hp i).le,Real.coe_toNNReal]
  exact sub_nonneg.mpr ((h_le_one i).trans (by exact_mod_cast ht))

/-- Actual selected physical past-cut readout with the original ManyLog
heat and piBall objects; both sides use that very pair's bias Q. -/
theorem selected_cut_original {α γ : ℝ} (A : RootAux.Admissible α γ)
    (p : ManyLog.Pair α γ) (t : ℝ≥0) (ht : 1 ≤ t) (y L k C₃ : ℝ) (i : ℕ) :
    physicalAncestorObs p.P p.X p.Y t p.m y L k C₃ i =
      ∫ w in {w | ManyLog.heat (p.Y ((t:ℝ)-h i).toNNReal w) (h i) y ≤ C₃*(h i)^k},
        p.piBall ((t:ℝ)-h i) y (L*r i) w ∂p.Q := by
  rw [physicalAncestorObs_original]
  dsimp only
  rw [← dyadic_cut_real t ht i]
  change (∫ w in {w | ManyLog.heat (p.Y ((t:ℝ)-h i).toNNReal w) (h i) y ≤ C₃*(h i)^k},
    (((gapState p.X p.Y ((t:ℝ)-h i).toNNReal w : Measure ℝ) (Metric.ball y (L*r i))) /
      ((gapState p.X p.Y ((t:ℝ)-h i).toNNReal w : Measure ℝ) univ)).toReal ∂p.Q) = _
  exact integral_congr_ae (ae_restrict_of_ae ((selected_piBall_eq A p ((t:ℝ)-h i) y (L*r i)).mono fun _ hw => hw.symm))

/-- Literal original ancestor estimate on the SAME actual selected
physical counterfamily. Its only assumptions are the actual Sampling
and SelectedAncestorRate outputs of the combined selection. -/
theorem selected_same_pair_ancestors {α γ : ℝ} (d : ManyLog.Data α γ)
    (p : ℕ → ManyLog.Pair.{0} α γ) (sample : ManyLog.Sampling d p ManyLog.cap)
    (hSel : SelectedAncestorRate p) :
    ∃ L C₃ c : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y| ≤ 1 →
      c*(N:ℝ)-E n ≤ ∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
        (∫ w in {w | ManyLog.heat ((p n).Y ((t:ℝ)-h i).toNNReal w) (h i) y ≤ C₃*(h i)^(powerIndex α γ)},
          (p n).piBall ((t:ℝ)-h i) y (L*r i) w ∂(p n).Q) := by
  obtain ⟨C,hC,hm,hrate⟩ := selected_ancestor_grid d.admissible p hSel
  obtain ⟨L,C₃,c,hL,hC₃,hc,H⟩ := ancestors_proof_of_C (H:=64) (C₀:=d.C) (B:=d.C)
    d.admissible hC (by norm_num) d.C_pos.le d.C_pos.le
  refine ⟨L,C₃,c,hL,hC₃,hc,?_⟩
  have H' := H (fun n => (p n).coef) (fun n => (p n).m)
    (fun n => (p n).m_pos) hm sample.offset (fun R _ => sample.exhausts R) hrate
  filter_upwards [H'] with N hN
  obtain ⟨E,hE,hElim,hn⟩ := hN
  refine ⟨E,hE,hElim,?_⟩
  filter_upwards [hn] with n hn'
  intro t ht ht' y hy
  have hbox := pair_box_actual d.C_pos.le (sample.boxes n)
  have hX : SchemePath (p n).input (p n).coef.scheme γ
      ((p n).base+(p n).m.toNNReal • (p n).π₀) (p n).X (p n).x := by
    rw [← (p n).inc_eq]; exact (p n).upper
  have H := hn' (d:=(p n).input) (p n).base (p n).π₀ hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
    hX (p n).lower t ht ht' y hy
  apply H.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [← physicalAncestorObs_original,selected_cut_original d.admissible (p n) t ht]

#print axioms selected_ancestor_grid
#print axioms pair_box_actual
#print axioms selected_piBall_eq
#print axioms selected_cut_original
#print axioms selected_same_pair_ancestors
end Unified.DotTakeover.JointSampling

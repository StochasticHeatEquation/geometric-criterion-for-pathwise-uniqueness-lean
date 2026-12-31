import Unified.Theory15.WeakPastDetectionTests
import Unified.Theory15.WeakPastDetectionWide

/-! Eliminate all tail requirements from the remaining coupling input.
At fixed compactly supported starts, a fixed compact OUTPUT interval
and a high-probability local estimate suffice. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local17.Physical
open SHEUnified.Group10Drift
universe v
variable {K : Law} {α γ b k L d R : ℝ} {μ ν : FM}

def boundaryInnerCost (R : ℝ) (μ ν : FM) :=
  ∫ y in {y : ℝ | R < |y|}ᶜ, heatKernel 128 y ∂(variation μ ν : Measure ℝ)

theorem boundary_variation_le_sum (μ ν : FM) :
    (variation μ ν : Measure ℝ) ≤ (μ : Measure ℝ) + (ν : Measure ℝ) := by
  change ((μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure).totalVariation ≤ _
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem boundary_gap_sides (R : ℝ) (μ ν : FM) :
    gap μ ν ≤ boundaryInnerCost R μ ν + tailTest 128 R μ + tailTest 128 R ν := by
  let E := {y : ℝ | R < |y|}
  have me : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun y : ℝ => |y|))
  have hp : (0:ℝ)<128 := by norm_num
  have i : Integrable (heatKernel 128) ((μ : Measure ℝ).restrict E) := (moment_int μ hp).integrableOn (s:=E)
  have j : Integrable (heatKernel 128) ((ν : Measure ℝ).restrict E) := (moment_int ν hp).integrableOn (s:=E)
  have le := Measure.restrict_mono (subset_refl E) (boundary_variation_le_sum μ ν)
  rw [Measure.restrict_add] at le
  have cmp := integral_mono_measure le (ae_of_all _ fun y => heatKernel_nonneg 128 y)
    (i.add_measure j)
  rw [integral_add_measure i j] at cmp
  unfold gap moment
  rw [← integral_add_compl me (moment_int (variation μ ν) hp),add_comm,add_assoc]
  exact add_le_add le_rfl cmp

def boundaryLocalTransport (K : Law) (k b : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ R : ℝ, 0 < R → ∀ M : ℝ, 0 < M → ∀ d : ℝ, 0 < d →
    ∃ (m : ℕ) (g : Fin m → SmoothTest) (δ : ℝ), 0 < δ ∧
      ∀ μ : FM, moment μ 128 ≤ L → (μ : Measure ℝ) {x : ℝ | R < |x|} = 0 →
      ∀ ν : FM, moment ν 128 ≤ L → (ν : Measure ℝ) {x : ℝ | R < |x|} = 0 →
        (∀ j, |(∫ x, (g j).val x ∂(μ : Measure ℝ)) -
          ∫ x, (g j).val x ∂(ν : Measure ℝ)| < δ) →
        ∃ (p : Measure (FM × FM)) (G : Set (FM × FM)), IsProbabilityMeasure p ∧
          p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
          MeasurableSet G ∧ p.real Gᶜ ≤ d ∧ ∀ᵐ w ∂p,
            w ∈ G → boundaryInnerCost M w.1 w.2 ≤ d

set_option maxHeartbeats 1800000 in
theorem boundary_compact_transport_of_local (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (near : boundaryLocalTransport K (powerIndex α γ) b) :
    boundaryCompactTransport K (powerIndex α γ) b := by
  let k := powerIndex α γ
  intro L hl R hr d hd
  let e := d/4/L
  have ep : 0 < e := by unfold e; positivity
  have h128 : (0:ℝ)<128 := by norm_num
  have large := strict_tail (actual_data actual) (by norm_num : (1:ℝ)<128) hb ep
  obtain ⟨M,hM,tail⟩ := ((eventually_gt_atTop (0:ℝ)).and large).exists
  obtain ⟨m,g,δ,hδ,close⟩ := near L hl R hr M hM (d/4) (by positivity)
  refine ⟨m,g,δ,hδ,?_⟩
  intro μ hm sm ν hn sn hp
  obtain ⟨p,G,pr,u,v,mg,bad,good⟩ := close μ hm sm ν hn sn hp
  let z := tailTest 128 M
  have aux (ξ : FM) (hξ : moment ξ 128 ≤ L) (f : FM × FM → FM) (mf : Measurable f)
      (map : p.map f = full K k b ξ) :
      Integrable (z ∘ f) p ∧ (∫ w, (z ∘ f) w ∂p) ≤ d/4 := by
    have ms : Measurable z := measurable_tailTest h128 M
    obtain ⟨it,_,bound⟩ := tail ξ
    rw [← map,integrable_map_measure ms.aestronglyMeasurable mf.aemeasurable] at it
    refine ⟨it,?_⟩
    have eq : (∫ w, (z ∘ f) w ∂p) = act (full K k b) z ξ := by
      rw [act,← map,integral_map mf.aemeasurable ms.aestronglyMeasurable]
      rfl
    exact eq.trans_le (bound.trans ((mul_le_mul_of_nonneg_left hξ ep.le).trans_eq
      (div_mul_cancel₀ _ hl.ne')))
  obtain ⟨ix,ex⟩ := aux μ hm Prod.fst measurable_fst u
  obtain ⟨iy,ey⟩ := aux ν hn Prod.snd measurable_snd v
  let h := Gᶜ.indicator (1 : FM × FM → ℝ)
  have ih : Integrable h p := (integrable_const (1:ℝ)).indicator mg.compl
  have eh : (∫ w, h w ∂p) ≤ d/4 := by
    unfold h
    rwa [integral_indicator_one mg.compl]
  let c := fun w => d/4 + h w + (z ∘ Prod.fst) w + (z ∘ Prod.snd) w
  refine ⟨p,c,pr,u,v,(((integrable_const _).add ih).add ix).add iy,?_,?_⟩
  · unfold c
    have i₁ : Integrable (fun w => d/4+h w) p := (integrable_const _).add ih
    have i₂ : Integrable (fun w => d/4+h w+(z ∘ Prod.fst) w) p := i₁.add ix
    rw [integral_add i₂ iy,integral_add i₁ ix,integral_add (integrable_const _) ih,
      integral_const,probReal_univ,one_smul]
    linarith
  · have nz (ξ : FM) : 0 ≤ z ξ := integral_nonneg fun _ => heatKernel_nonneg _ _
    filter_upwards [good] with w hw
    unfold c h
    by_cases mem : w ∈ G
    · rw [indicator_of_notMem (show w ∉ Gᶜ from fun a => a mem),add_zero]
      exact (min_le_right _ _).trans ((boundary_gap_sides M w.1 w.2).trans
        (add_le_add (add_le_add (hw mem) le_rfl) le_rfl))
    rw [indicator_of_mem (mem_compl mem),Pi.one_apply]
    exact (min_le_left _ _).trans (((le_add_of_nonneg_left (by positivity : 0 ≤ d/4)).trans
      (le_add_of_nonneg_right (nz _))).trans (le_add_of_nonneg_right (nz _)))

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_variation_le_sum
#print axioms Unified.Local17.Physical.boundary_variation_le_sum
#check @Unified.Local17.Physical.boundary_gap_sides
#print axioms Unified.Local17.Physical.boundary_gap_sides
#check @Unified.Local17.Physical.boundary_compact_transport_of_local
#print axioms Unified.Local17.Physical.boundary_compact_transport_of_local

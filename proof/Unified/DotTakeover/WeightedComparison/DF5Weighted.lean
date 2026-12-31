import Unified.DotTakeover.WeightedComparison.DF5L1
import MeasureInputs
import Actual.FullSolution

/-! Weighted comparison at every deterministic physical time.  The proof only
    needs the marginal path and mass theorems.  No restart, spectral estimate,
    off-box estimate, or choice of a comparison solution enters. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000

attribute [local instance] slabTimeProb slabSpaceProb
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}


def WeightedStatement (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (u v : Paths.Field Ω) (k : ℝ) : Prop :=
  let G := meanGap P (realPath X) (realPath Y)
  (∀ s, 0 ≤ G s) ∧ LocallyIntegrableOn G (Ioi 0) ∧
  ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ E : ℝ → ℝ → Ω → ℝ,
    Measurable (fun p : (ℝ × ℝ) × Ω => E p.1.1 p.1.2 p.2) ∧
    (∀ s x, E s x =ᵐ[P] P[rawError X Y u v s h k x | F (s-400*h).toNNReal]) ∧
    ∀ s : ℝ, 400*h < s →
      (∀ x, Integrable (rawError X Y u v s h k x) P) ∧
      Integrable (fun x => weight x * ∫ w, max (E s x w) 0 ∂P) ∧
      (∫ r in Icc (0:ℝ) 1, G (s+h*r) - Real.exp (h*r/2) * G s) ≤
        h^k * ∫ x, weight x * ∫ w, max (E s x w) 0 ∂P

theorem weighted_section (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (mx : massInput P μ X) (my : massInput P μ Y)
    (hh : 0 < h) (hs : 400*h < s) (k : ℝ)
    (E : ℝ → Ω → ℝ) (me : Measurable (Function.uncurry E))
    (ce : ∀ᵐ x, E x =ᵐ[P] P[rawError X Y u v s h k x | F (s-400*h).toNNReal]) :
    let G := meanGap P (realPath X) (realPath Y)
    Integrable (fun x => weight x * ∫ w, max (E x w) 0 ∂P) ∧
    (∫ r in Icc (0:ℝ) 1, G (s+h*r) - Real.exp (h*r/2) * G s) ≤
      h^k * ∫ x, weight x * ∫ w, max (E x w) 0 ∂P := by
  let G := meanGap P (realPath X) (realPath Y)
  have sp : 0 < s := by linarith
  have ig := (gapAtTime px py mx my sp).1
  have iG := gapOnSlab px py mx my sp hh
  have iH := slabHeatIntegrable px py sp hh ig
  obtain ⟨L,mL,eL⟩ := errorVersion px py sp h
  have sh : Integrable (Function.uncurry (shiftedBox h L))
      (volume.prod (P.prod (slabTime.prod slabSpace))) := by
    refine shiftedIntegrable L mL _ (iG.add iH) ?_ h
    filter_upwards [eL,errorDisintegration px py sp hh] with w ew dw
    rw [ew]
    exact dw.mono fun _ hr => ⟨hr.1,hr.2.2⟩
  have e : ∀ᵐ x, E x =ᵐ[P] P[boxAverage h k L x | F (s-400*h).toNNReal] := by
    filter_upwards [ce] with x ex
    apply ex.trans
    apply condExp_congr_ae
    rw [rawEqualsBox X Y u v hh s k x]
    filter_upwards [eL] with w ew
    simp only [boxAverage,ew]
  have iu := shifted_positive L hh k (s-400*h).toNNReal sh E me e
  obtain ⟨it,ih,ij,ie,id⟩ := signedIdentity px py hh hs k ig iG E ce
  refine ⟨iu,weightedComparison (G := G) hh it ih ij ?_ id iu ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hp := mul_nonneg hh.le hr.1
    unfold G meanGap
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun w => (heatGapBound hp _ _).1)
      (ig.const_mul _) (ae_of_all _ fun w => (heatGapBound hp _ _).2)
  filter_upwards [ie] with x ix
  exact mul_le_mul_of_nonneg_left
    (integral_mono ix ix.pos_part (fun _ => le_max_left _ _)) (Real.exp_pos _).le

theorem weighted_paths (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (mx : massInput P μ X) (my : massInput P μ Y)
    (k : ℝ) : WeightedStatement P F X Y u v k := by
  refine ⟨fun _ => integral_nonneg fun _ => gap_nonneg _ _,gapLocally px py mx my,?_⟩
  intro h hh _
  obtain ⟨E,mE,eE⟩ := joint_error px py hh k
  refine ⟨E,mE,eE,fun s hs => ⟨raw_integrable px py mx my hh (by linarith : 0 < s) k,?_⟩⟩
  have me : Measurable (Function.uncurry (E s)) :=
    mE.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact weighted_section px py mx my hh hs k (E s) me (ae_of_all _ (eE s))

/-- The version can also be arbitrary, so the identical sequence can be used
    for the integrated positive error and the averaged inequality. -/
theorem weighted_sequence (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (mx : massInput P μ X) (my : massInput P μ Y)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v k E) :
    let G := meanGap P (realPath X) (realPath Y)
    ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)),
      (∫ r in Icc (0:ℝ) 1, G (s+scale n*r) - Real.exp (scale n*r/2) * G s) ≤
        scale n ^ k * spatialError P E n s := by
  refine fun n => ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,(ei n).2] with s hs es
  have me : Measurable (Function.uncurry (E n s)) :=
    (ei n).1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (weighted_section px py mx my (scalePos n) hs k (E n s) me es).2

theorem error_sequence (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (k : ℝ) :
    ∃ E, errorInput P F X Y u v k E := by
  choose E mE eE using fun n => joint_error px py (scalePos n) k
  exact ⟨E,fun n => ⟨mE n,ae_of_all _ fun s => ae_of_all _ (eE n s)⟩⟩

variable [F.IsRightContinuous] [F.IsComplete P]
open SHEClosed.Actual.Regularity

theorem weighted_white {W : WhiteNoise P F} (hμ : μ ≠ 0)
    (px : Gaussian.WeakSolution W γ μ X u) (py : Gaussian.WeakSolution W γ μ Y v) :
    WeightedStatement P F X Y u v (SHEClosed.Joint.scaling 2 γ) :=
  weighted_paths ((gaussian_iff hμ).mpr px).paths ((gaussian_iff hμ).mpr py).paths
    (gaussianMassVariation px).1 (gaussianMassVariation py).1 _

theorem weighted_jump {a : Stable.Index} {D : Stable.MarkedPRM a P F} (hμ : μ ≠ 0)
    (px : Stable.LocalWeakSolution D γ μ X u) (py : Stable.LocalWeakSolution D γ μ Y v) :
    WeightedStatement P F X Y u v (SHEClosed.Joint.scaling a.val γ) :=
  weighted_paths ((stable_iff hμ).mpr px).paths ((stable_iff hμ).mpr py).paths
    (stableMassVariation px).1 (stableMassVariation py).1 _

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.WeightedStatement
#print axioms CriticalGeometry.DF5.WeightedStatement
#check @CriticalGeometry.DF5.weighted_section
#print axioms CriticalGeometry.DF5.weighted_section
#check @CriticalGeometry.DF5.weighted_paths
#print axioms CriticalGeometry.DF5.weighted_paths
#check @CriticalGeometry.DF5.weighted_sequence
#print axioms CriticalGeometry.DF5.weighted_sequence
#check @CriticalGeometry.DF5.error_sequence
#print axioms CriticalGeometry.DF5.error_sequence
#check @CriticalGeometry.DF5.weighted_white
#print axioms CriticalGeometry.DF5.weighted_white
#check @CriticalGeometry.DF5.weighted_jump
#print axioms CriticalGeometry.DF5.weighted_jump

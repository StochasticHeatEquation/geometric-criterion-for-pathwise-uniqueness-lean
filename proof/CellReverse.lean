import CellVersion

/-! Lift the ordinary equation of the given process to the record law. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open Unified.Theory11 SHEUnified.R4 SHEClosed.Actual.Tight Unified.Theory12
namespace DotCM.Cells
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {S : Finset ℤ}

theorem probability_up {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ}
    {r : Ω → Δ} (hr : MeasurePreserving r P Q)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {f' : ℕ → Δ → ℝ} {g' : Δ → ℝ}
    (hf : ∀ n, Measurable (f' n)) (hg : Measurable g')
    (he : ∀ n, ∀ᵐ ω ∂P, f' n (r ω) = f n ω) (he' : ∀ᵐ ω ∂P, g' (r ω) = g ω)
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure Q f' atTop g' := by
  rw [tendstoInMeasure_iff_dist] at *
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun n => ?_)
  have hm : MeasurableSet {x | ε ≤ dist (f' n x) (g' x)} :=
    measurableSet_le measurable_const ((hf n).dist hg)
  dsimp only
  rw [← hr.measure_preimage hm.nullMeasurableSet]
  apply measure_congr
  filter_upwards [he n,he'] with ω h1 h2
  simp only [mem_setOf_eq,mem_preimage,h1,h2]

theorem residual_meas (M : Model S) (i : S) (t : ℝ≥0)
    {X : ℝ≥0 → Ω → State S} (hm : ∀ u, Measurable (X u))
    (hc : ∀ ω j, Continuous (fun u => X u ω j)) :
    Measurable (fun ω => cellResidual M.l M.e M.b 0 X t ω i) := by
  have hm' (s : ℝ) : Measurable (fun ω => heatDrift M.l (fun r => X r ω) i s) := by
    have hz (k : ℤ) : Measurable (fun ω => zeroOutside S (X s.toNNReal ω) k) := by
      unfold zeroOutside
      split
      · exact (measurable_pi_apply _).comp (hm _)
      · exact measurable_const
    exact (((hz _).add (hz _)).sub
      (measurable_const.mul ((measurable_pi_apply i).comp (hm _)))).div_const _
  have hc' (ω : Ω) : Continuous (fun s => heatDrift M.l (fun r => X r ω) i s) := by
    have hz (k : ℤ) : Continuous (fun s : ℝ => zeroOutside S (X s.toNNReal ω) k) := by
      unfold zeroOutside
      split
      · exact (hc ω _).comp (show Continuous Real.toNNReal by fun_prop)
      · exact continuous_const
    exact (((hz _).add (hz _)).sub (continuous_const.mul
      ((hc ω i).comp (show Continuous Real.toNNReal by fun_prop)))).div_const _
  have h := measurable_uncurry_of_continuous_of_measurable
    (u:=fun s ω => heatDrift M.l (fun r => X r ω) i s) hc' hm'
  have hi := h.stronglyMeasurable.integral_prod_left
    (μ:=volume.restrict (Ioc (0:ℝ) (t:ℝ)))
  have he (ω : Ω) : pushPath (0 : S → ℝ≥0 → ℝ) M.e M.b (fun r => X r ω) t i = 0 := by
    simp [pushPath,pushTerm]
  have ht : (0:ℝ) ≤ (t:ℝ) := t.val_nonneg
  simp only [cellResidual,he,sub_zero,intervalIntegral.integral_of_le ht]
  exact (((measurable_pi_apply i).comp (hm t)).sub ((measurable_pi_apply i).comp (hm 0))).sub
    hi.measurable

variable [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F) (M : Model S)
    {Y : ℝ≥0 → Ω → State S} {X : ℝ≥0 → NoiseRecord → State S}
    {Z : S → ℝ≥0 → Ω → ℝ}

theorem grid_up (ha : ∀ i t, Measurable[aug P (W.rawFiltration t)] (fun ω => Y t ω i))
    (hm : ∀ t, Measurable (X t)) (hc : ∀ w i, Continuous (fun t => X t w i))
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t (totalWhite W ω))
    (hz : ∀ j t, ∀ᵐ ω ∂P, W.value (cell M j 0 t) ω / Real.sqrt M.l = Z j t ω)
    (hu : GaussianGridSolution P F Z M.l M.e M.b 0 Y) :
    GaussianGridSolution (law W trivialLaw) (history W trivialLaw) (coordinate W M)
      M.l M.e M.b 0 (pathRead W X) := by
  refine ⟨lift_adapted W ha hm he,ae_of_all _ fun w => hc _,?_⟩
  intro i t
  obtain ⟨L,hL⟩ := M.lip
  have hx (s : ℝ≥0) : Measurable (pathRead W X s) :=
    (hm s).comp (input_meas W trivialLaw).fst
  have hH (s : ℝ≥0) : Measurable (cellNoise M.l M.e M.b (pathRead W X) i s) :=
    measurable_const.mul (hL.continuous.measurable.comp ((measurable_pi_apply i).comp (hx s)))
  have hW (s : ℝ≥0) : Measurable (coordinate W M i s) :=
    (noise_meas W trivialLaw (cell M i 0 s)).div_const _
  refine probability_up (lift_unit W) (fun n => Cross.ito_meas hH hW n t)
    (residual_meas M i t hx (fun w => hc _)) ?_ ?_ (hu.equation i t)
  · intro n
    filter_upwards [he,hz i t,ae_all_iff.mpr fun j => hz i (meshTime n j)] with ω e ht hmesh
    have ex (s) : pathRead W X s (readInput W trivialLaw (fun _ => ()) ω) = Y s ω := (e s).symm
    have ez (s) : coordinate W M i s (readInput W trivialLaw (fun _ => ()) ω) =
        W.value (cell M i 0 s) ω / Real.sqrt M.l := rfl
    simp only [itoApprox,leftSum,meshValues,meshChange,Pi.sub_apply,cellNoise,ex,ez,ht,hmesh]
  · filter_upwards [he] with ω e
    have ex (s) : pathRead W X s (readInput W trivialLaw (fun _ => ()) ω) = Y s ω := (e s).symm
    simp only [cellResidual,ex]

end DotCM.Cells
#print axioms DotCM.Cells.probability_up
#print axioms DotCM.Cells.residual_meas
#print axioms DotCM.Cells.grid_up

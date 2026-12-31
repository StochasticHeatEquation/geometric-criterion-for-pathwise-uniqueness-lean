import Group07.Scalar
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- Populate every field of the original K2 AtomicOn witness on the specified
strip, including the input energy of differences on a common refinement. -/
theorem atomic_on_of_native [IsProbabilityMeasure P] {D : PlaneNoise P F k}
    {μ : FiniteMeasure ℝ} {b : Scheme 2} {hk : 0 < k}
    (hp : Paths.PredictableField F.predictable v)
    (hv : ∀ᵐ ω ∂P, Valid (slices v ω))
    (hs : NativeMild D μ b hk γ v T) :
    AtomicOn P μ b hk γ v T := by
  obtain ⟨G,J,Z,M,hG,grid,hJ,hy,hX⟩ := hs
  refine ⟨Z,fun j => ‖J j‖^2,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨_,_,ha⟩ := grid j j
    exact simple_count_sum hk (ordered_to_simple (paired_column ha true)).1
  · intro ε hε
    obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp hJ.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨j,fun l hl r hr => ?_⟩
    obtain ⟨_,_,ha⟩ := grid l r
    refine ⟨‖J l - J r‖^2,simple_count_sum hk (ordered_to_simple (paired_difference ha)).1,?_⟩
    have hlt := hj l hl r hr
    rw [dist_eq_norm] at hlt
    exact (pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hε.le)
  · have he := ENNReal.tendsto_ofReal (hJ.norm.pow 2)
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,kernel_energy b hp hG] at he
    exact he
  · refine hy.congr (fun _ => EventuallyEq.rfl) ?_
    filter_upwards [X_ae T hp (path_rep hv),hX] with ω hw hw'
    have eq : X T v ω = deterministic T μ hk + M ω := Lp.ext (hw.trans hw'.symm)
    simp [eq]

theorem native_interfaces [IsProbabilityMeasure P] {D : PlaneNoise P F k}
    {μ : FiniteMeasure ℝ} {b : Scheme 2} {hk : 0 < k} (h : Admissible 2 γ)
    (hp : Paths.PredictableField F.predictable v) (hn : 2 ≤ k)
    (hs : ∀ T : ℕ, 0 < T → GridEquation D μ b hk γ v T) :
    (∀ᵐ ω ∂P, Valid (slices v ω)) ∧ ∀ T : ℕ, 0 < T →
      AtomicOn P μ b hk γ v T ∧ CountEquation P D.count μ b hk γ v T := by
  have hm (T : ℕ) (hT : 0 < T) := native_of_grid h hp (hs T hT)
  have hv := (count_shots_inputs hp hn (fun T hT => native_count_shots (hm T hT))).1
  exact ⟨hv,fun T hT =>
    ⟨atomic_on_of_native hp hv (hm T hT),native_count_equation hp hv (hm T hT)⟩⟩

end SHEUnified.K2

#check SHEUnified.K2.atomic_on_of_native
#print axioms SHEUnified.K2.atomic_on_of_native
#check SHEUnified.K2.native_interfaces
#print axioms SHEUnified.K2.native_interfaces

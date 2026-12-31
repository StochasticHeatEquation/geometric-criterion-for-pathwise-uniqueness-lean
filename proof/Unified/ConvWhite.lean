import Unified.ConvIntegrand
import Unified.ConvPair
import Unified.ConvWalsh

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv

variable {Ω : Type*} {u : Paths.Field Ω} {γ : ℝ} {T : ℝ≥0}

theorem potential_off (G : Mild.Source) {s : ℝ≥0} (hs : s ∉ Ioc 0 T) (y : ℝ) :
    G.potential T (s,y) = 0 := by
  unfold Mild.Source.potential
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have h : s ∉ Ioc 0 v.toNNReal :=
    fun h' => hs ⟨h'.1,h'.2.trans (Real.toNNReal_le_iff_le_coe.mpr hv.2)⟩
  simp only [Mild.Source.kernel, Mild.backward, Mild.onTime, indicator_of_notMem h]

theorem integrand_pair (G : Mild.Source) (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) :
    (fun s ω y => inner ℝ (test G) (Tail.window 0 T (integrand T γ u) s ω y)) =
      Gaussian.integrand γ u (G.potential T) := by
  funext s ω y
  unfold Tail.window Gaussian.integrand
  split_ifs with hs
  · rw [integrand,real_inner_smul_right,atom_pair G T s y hs.1,mul_comm]
  · rw [inner_zero_right,potential_off G hs,zero_mul]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {W : WhiteNoise P F}
    {ι : Type*} {b : HilbertBasis ι ℝ Space} {M : ℝ≥0 → Ω → Space}

/-- The Hilbert integral already includes the Gaussian normalization √2. -/
theorem gaussian_pair (h : Gaussian.Solution W γ μ X u)
    (j : Tail.Walsh W b (integrand_pred h.paths.predictable T γ) (gaussian_clock h T) M)
    (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω) := by
  have hj := j.scalarize (test G)
  rw [integrand_pair] at hj
  obtain ⟨hp,hl,he⟩ := hj
  obtain ⟨_,_,hd⟩ := h.duality T G
  filter_upwards [he,hd] with ω hw hw'
  rw [inner_add_right,init_pair,hw T]
  exact hw'.2

end Unified.Conv
#print axioms Unified.Conv.gaussian_pair

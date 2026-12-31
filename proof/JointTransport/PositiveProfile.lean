import JointTransport.Limit
import Unified.DotTakeover.GroupBoxAll

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc)
open SHEClosed.Actual

universe v

/-- On each window take the positive part. This is defined on all of
the ambient local L¹ space, even off the support of every actual law. -/
def positiveProfile (z : BoxTight.LocalL1) : Profile := by
  refine ⟨fun n => Lp.posPart (z.val n),?_⟩
  obtain ⟨g,hg⟩ := z.property
  let f : ℝ → ℝ := fun x => max (g x) 0
  have he (n : ℕ) : ⇑(Lp.posPart (z.val n)) =ᵐ[bandMeasure n] f := by
    filter_upwards [Lp.coeFn_posPart (z.val n),hg n] with x hx hx'
    exact hx.trans (congrArg (fun r : ℝ => max r 0) hx')
  refine ⟨f,⟨locallyIntegrable_iff.mpr ?_,ae_of_all _ (fun _ => le_max_right _ _)⟩,he⟩
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_ge R
  have sub : K ⊆ window n := fun x hx =>
    abs_le.mp (by simpa only [Real.norm_eq_abs] using (hR x hx).trans hn)
  have h : IntegrableOn f (window n) volume :=
    (memLp_one_iff_integrable.mp (Lp.memLp (Lp.posPart (z.val n)))).congr (he n)
  exact h.mono_set sub

theorem positiveProfile_cont : Continuous positiveProfile := by
  have hc : Continuous (fun z : BoxTight.LocalL1 => (z.val : BoxTight.Blocks)) :=
    (show Topology.IsInducing (fun z : BoxTight.LocalL1 => (z.val : BoxTight.Blocks))
      from ⟨rfl⟩).continuous
  apply Continuous.subtype_mk
  exact continuous_pi fun n => Lp.continuous_posPart.comp ((continuous_apply n).comp hc)

/-- Exact recovery on every compatible nonnegative family, without
requesting any jointly measurable choice of a representative. -/
theorem positiveProfile_density {z : BoxTight.LocalL1} {f : ℝ → ℝ≥0}
    (hf : ∀ n, (z.val n : ℝ → ℝ) =ᵐ[BoxTight.measure n] fun x => (f x : ℝ)) :
    density (read (positiveProfile z)) = Paths.densityMeasure f := by
  have hw (n : ℕ) : read (positiveProfile z) =ᵐ[bandMeasure n] fun x => (f x : ℝ) := by
    apply (read_cut (positiveProfile z) n).symm.trans
    filter_upwards [Lp.coeFn_posPart (z.val n),hf n] with x hx he
    exact hx.trans (by rw [he,max_eq_left (f x).coe_nonneg])
  have ha (n : ℕ) : ∀ᵐ x ∂volume, x ∈ window n → read (positiveProfile z) x = (f x : ℝ) :=
    (ae_restrict_iff' (show MeasurableSet (window n) from measurableSet_Icc)).mp (hw n)
  apply withDensity_congr_ae
  filter_upwards [ae_all_iff.mpr ha] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  simp only [hx n (abs_le.mp hn), ENNReal.ofReal_coe_nnreal]

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.positiveProfile
#print axioms Unified.JointTransport.Rigidity.positiveProfile
#check @Unified.JointTransport.Rigidity.positiveProfile_cont
#print axioms Unified.JointTransport.Rigidity.positiveProfile_cont
#check @Unified.JointTransport.Rigidity.positiveProfile_density
#print axioms Unified.JointTransport.Rigidity.positiveProfile_density

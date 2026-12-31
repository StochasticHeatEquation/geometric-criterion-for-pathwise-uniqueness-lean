import Unified.AbsorbedSpectral.Block
import JointTransport.PositiveProfile
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (positiveL1loc)
open SHEClosed.Actual.BoxTight (consistent consistent_closed)

theorem profile_set_eq :
    {v : ∀ n, Band n | ∃ g : ℝ → ℝ, positiveL1loc g ∧
      ∀ n, ⇑(v n) =ᵐ[bandMeasure n] g} =
    consistent ∩ {v : ∀ n, Band n | ∀ n, Lp.posPart (v n) = v n} := by
  ext v
  change (∃ g, positiveL1loc g ∧ ∀ n, ⇑(v n) =ᵐ[bandMeasure n] g) ↔
    (∃ g : ℝ → ℝ, ∀ n, ⇑(v n) =ᵐ[bandMeasure n] g) ∧
      (∀ n, Lp.posPart (v n) = v n)
  constructor
  · rintro ⟨g,hg,hv⟩
    refine ⟨⟨g,hv⟩,fun n => Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_posPart (v n),hv n,ae_restrict_of_ae hg.2] with x hx hv' hpos
    rw [hx,hv',max_eq_left (show (0:ℝ) ≤ g x from hpos)]
  · rintro ⟨⟨g,hg⟩,hv⟩
    let f : ℝ → ℝ := fun x => max (g x) 0
    have he (n : ℕ) : ⇑(v n) =ᵐ[bandMeasure n] f := by
      have h := Lp.coeFn_posPart (v n)
      rw [hv n] at h
      filter_upwards [h,hg n] with x hx h'
      exact hx.trans (congrArg (max · 0) h')
    refine ⟨f,⟨locallyIntegrable_iff.mpr ?_,ae_of_all _ fun _ => le_max_right _ _⟩,he⟩
    intro K hK
    obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n,hn⟩ := exists_nat_ge R
    have sub : K ⊆ window n := fun x hx =>
      abs_le.mp (by simpa only [Real.norm_eq_abs] using (hR x hx).trans hn)
    have h : IntegrableOn f (window n) volume :=
      (memLp_one_iff_integrable.mp (Lp.memLp (v n))).congr (he n)
    exact h.mono_set sub

theorem profile_closed : IsClosed {v : ∀ n, Band n | ∃ g : ℝ → ℝ, positiveL1loc g ∧
    ∀ n, ⇑(v n) =ᵐ[bandMeasure n] g} := by
  rw [profile_set_eq]
  apply consistent_closed.inter
  apply IsSeqClosed.isClosed
  intro q v hq ht n
  have hn := tendsto_pi_nhds.mp ht n
  exact tendsto_nhds_unique (Lp.continuous_posPart.continuousAt.tendsto.comp hn)
    (hn.congr' (Eventually.of_forall fun j => (hq j n).symm))

instance profilePolish : PolishSpace Profile := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (bandMeasure n) := by infer_instance
  have (n : ℕ) : SecondCountableTopology (Band n) := Lp.SecondCountableTopology
  have : PolishSpace (∀ n, Band n) := inferInstance
  exact profile_closed.polishSpace

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.profilePolish

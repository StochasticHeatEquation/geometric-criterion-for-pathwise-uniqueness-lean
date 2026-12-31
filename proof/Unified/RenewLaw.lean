import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transfer of the joint driver law from countable approximations of a stopping time. -/
open MeasureTheory Set Filter Topology
namespace Unified.Shift

private theorem simultaneous {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] {X : ℕ → ι → Ω → E} {Y : ι → Ω → E}
    (ht : ∀ i, TendstoInMeasure P (fun n ↦ X n i) atTop (Y i)) (J : Finset ι) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ ω ∂P, ∀ i ∈ J, Tendsto (fun n ↦ X (k n) i ω) atTop (𝓝 (Y i ω)) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,ae_of_all _ fun _ i hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert i J _ ih =>
    obtain ⟨k,hk,hw⟩ := ih
    obtain ⟨j,hj,ht'⟩ := ((ht i).comp hk.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨k ∘ j,hk.comp hj,?_⟩
    filter_upwards [hw,ht'] with ω hω hω' l hl
    rcases Finset.mem_insert.mp hl with rfl|h
    · exact hω'
    · exact (hω _ h).comp hj.tendsto_atTop

private theorem map_of_ae {Ω E : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsFiniteMeasure Q] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℕ → Ω → E} {Y : Ω → E}
    (hx : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (he : ∀ n, Q.map (X n) = Q.map (X 0)) {k : ℕ → ℕ}
    (ht : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ X (k n) ω) atTop (𝓝 (Y ω))) :
    Q.map Y = Q.map (X 0) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hy.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hc : Tendsto (fun n ↦ ∫ ω, f (X (k n) ω) ∂Q) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp (hx _)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
      (ht.mono fun _ hω ↦ (f.continuous.tendsto _).comp hω)
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_))
  rw [← he (k n), integral_map (hx _).aemeasurable f.continuous.measurable.aestronglyMeasurable]

/-- Pass independence and joint law to coordinatewise limits in probability.
Only finite projections need a common subsequence, even for uncountable profiles. -/
theorem profile_law {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → ι → Ω → E} {Y Z : ι → Ω → E}
    (hx : ∀ n i, Measurable (X n i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ht : ∀ i, TendstoInMeasure P (fun n => X n i) atTop (Y i))
    {B : Set Ω} (hb : MeasurableSet B)
    (h : ∀ n (S : Set (ι → E)), MeasurableSet S →
      P (B ∩ (fun ω i => X n i ω) ⁻¹' S) = P B * P ((fun ω i => Z i ω) ⁻¹' S))
    (S : Set (ι → E)) (hs : MeasurableSet S) :
    P (B ∩ (fun ω i => Y i ω) ⁻¹' S) = P B * P ((fun ω i => Z i ω) ⁻¹' S) := by
  have hm (n) : Measurable (fun ω i ↦ X n i ω) := measurable_pi_iff.mpr (hx n)
  have hmY : Measurable (fun ω i ↦ Y i ω) := measurable_pi_iff.mpr hy
  have hmZ : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hz
  have he (n) : (P.restrict B).map (fun ω i ↦ X n i ω) = P B • P.map (fun ω i ↦ Z i ω) := by
    ext s hs'
    rw [Measure.map_apply (hm n) hs', Measure.restrict_apply' hb, inter_comm _ B,
      smul_apply, Measure.map_apply hmZ hs']
    exact h n s hs'
  have hlim : (P.restrict B).map (fun ω i ↦ Y i ω) = (P.restrict B).map (fun ω i ↦ X 0 i ω) := by
    apply IsProjectiveLimit.unique (P := fun J : Finset ι ↦
      (P.restrict B).map (fun ω (j : J) ↦ X 0 j.val ω))
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) hmY]
      obtain ⟨k,_,ht'⟩ := simultaneous ht J
      refine map_of_ae (X := fun n ω (j : J) ↦ X n j.val ω)
        (Y := fun ω (j : J) ↦ Y j.val ω) (k := k)
        (fun n ↦ measurable_pi_iff.mpr fun j ↦ hx n j.val)
        (measurable_pi_iff.mpr fun j ↦ hy j.val) ?_ ?_
      · intro n
        have hp := congrArg (Measure.map (J.restrict (π := fun _ ↦ E))) ((he n).trans (he 0).symm)
        rw [Measure.map_map (Finset.measurable_restrict J) (hm n),
          Measure.map_map (Finset.measurable_restrict J) (hm 0)] at hp
        exact hp
      · exact ae_restrict_of_ae (ht'.mono fun ω hw ↦ tendsto_pi_nhds.mpr fun j ↦ hw j.val j.property)
    · intro J
      rw [Measure.map_map (Finset.measurable_restrict J) (hm 0)]
      rfl
  have heS := congrArg (fun μ : Measure (ι → E) ↦ μ S) (hlim.trans (he 0))
  rw [Measure.map_apply hmY hs, Measure.restrict_apply' hb, inter_comm _ B,
    smul_apply, Measure.map_apply hmZ hs] at heS
  exact heS

end Unified.Shift
#print axioms Unified.Shift.profile_law

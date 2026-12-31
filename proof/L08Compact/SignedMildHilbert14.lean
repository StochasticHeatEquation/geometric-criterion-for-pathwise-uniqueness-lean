import L08Compact.SignedStableLinear14
import Unified.Theory15.MildAfterCutRead
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut BoundedContinuousFunction
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Stable Unified.Tail Unified.Theory15.AfterCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : MarkedPRM α P F}
    {a d : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Paths.Process Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

def realD (d : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (p : ℝ × ℝ) := d p.1.toNNReal ω p.2

/-- The signed left density is read against bounded continuous tests.
This follows from equality of the actual signed measure with d dy;
no order or positive-part decomposition of the paths is imposed. -/
def LeftDensity (P : Measure Ω) (X Y : Paths.Process Ω)
    (d : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ∀ f : ℝ →ᵇ ℝ,
    pair ((fun t => X t ω).leftLim s.toNNReal) f -
      pair ((fun t => Y t ω).leftLim s.toNNReal) f =
      ∫ y, f y * d s.toNNReal ω y

theorem current_density (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (h : LeftDensity P X Y d) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ∀ f : ℝ →ᵇ ℝ,
      pair (X s.toNNReal ω) f - pair (Y s.toNNReal ω) f =
      ∫ y, f y * d s.toNNReal ω y := by
  filter_upwards [hc,hc',h] with ω hx hy hd
  filter_upwards [ae_restrict_of_ae (Unified.Mild.current_eq_left hx),
    ae_restrict_of_ae (Unified.Mild.current_eq_left hy),hd] with s hs hs' hds
  intro f
  rw [hs,hs']
  exact hds f

theorem integrate_density (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) (h : LeftDensity P X Y d)
    (hd : ∀ᵐ ω ∂P, MemLp (realD d ω) 2 (slab 0 1)) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ p, G.g p * realD d ω p ∂slab 0 1) =
      ∫ s in Ioc (0:ℝ) 1, (pair (X s.toNNReal ω) (G.slice s) -
        pair (Y s.toNNReal ω) (G.slice s)) := by
  filter_upwards [current_density hc hc' h,hd] with ω hw hmem
  have hg : MemLp G.g 2 (slab 0 1) := (Unified.Conv.source_mem G).restrict _
  have hi : Integrable (fun p => G.g p * realD d ω p) (slab 0 1) := hg.integrable_mul hmem
  rw [slab_eq,NNReal.coe_zero,NNReal.coe_one] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hw] with s hs
  exact (hs (G.slice s)).symm

theorem separateLp {f : Ω → ℝ × ℝ → ℝ} {k : Ω → E 0 1}
    (hf : ∀ᵐ ω ∂P, MemLp (f ω) 2 (slab 0 1))
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P,
      (∫ p, G.g p * f ω p ∂slab 0 1) = inner ℝ (observe 0 1 G) (k ω)) :
    ∀ᵐ ω ∂P, f ω =ᵐ[slab 0 1] k ω := by
  have hs := measurable_region 0 1
  have hi : ∀ᵐ ω ∂P, LocallyIntegrable ((region 0 1).indicator (f ω)) volume :=
    hf.mono fun _ hw => ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hw).locallyIntegrable (by norm_num)
  have hj : ∀ᵐ ω ∂P, LocallyIntegrable ((region 0 1).indicator (k ω)) volume :=
    .of_forall fun ω => ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
      (Lp.memLp (k ω))).locallyIntegrable (by norm_num)
  have hid := Conv.separate (f := fun ω => (region 0 1).indicator (f ω))
    (k := fun ω => (region 0 1).indicator (k ω)) hi hj (fun G => by
      filter_upwards [he G] with ω hw
      simp only [← indicator_mul_right]
      rw [integral_indicator hs,integral_indicator hs,hw,observe_pair])
  filter_upwards [hid] with ω hw
  filter_upwards [ae_restrict_of_ae hw,ae_restrict_mem hs] with p hp h
  simpa only [indicator_of_mem h] using hp

theorem scalar_input (a : ℝ≥0 → Ω → ℝ → ℝ) (G : Mild.Source) :
    markedSlice (fun ω s y => inner ℝ (observe 0 1 G) (DotCMCompact.SignedSource.noiseInput a s ω y))
      0 1 univ = testedMark a (G.potential 1) := by
  ext z
  by_cases hz : z.2 ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) 1
  · have h0 : 0 < z.2.1 := hz.2.1
    simp only [markedSlice,testedMark,indicator_of_mem hz,DotCMCompact.SignedSource.noiseInput,
      inner_smul_right, RCLike.conj_to_real, testedCoeff]
    rw [Unified.Theory15.AfterCut.atom_pair G (show (0:ℝ≥0) ≤ z.2.1 from bot_le) z.2.2.1,
      Conv.atom_pair G 1 z.2.1 z.2.2.1 h0]
    ring
  · simp only [markedSlice,testedMark,indicator_of_notMem hz]

theorem stable_mild (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω)
    (hd : LeftDensity P X Y d)
    (hm : ∀ᵐ ω ∂P, MemLp (realD d ω) 2 (slab 0 1))
    (hS : ∀ᵐ ω ∂P, ∀ᵐ q ∂(S ω).toMeasure, 0 < q.1)
    {J : Test → Ω → ℝ} (op : SignedOperator P X Y 1 J)
    (hread : ∀ f, Good f → ∃ I, Compensated D (testedMark a f) I ∧
      (J f =ᵐ[P] fun ω => I 1 ω + sourceTest S f ω)) :
    ∃ M, Tail.Jump (basis 0 1) D (DotCMCompact.SignedSource.noiseInput a) 0 1 univ M ∧
      ∀ᵐ ω ∂P, ∃ h : MemLp (realD d ω) 2 (slab 0 1),
        h.toLp (realD d ω) = M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω) := by
  obtain ⟨M,hM⟩ := Tail.jump_exists (basis 0 1) D (DotCMCompact.SignedSource.input_pred p)
    MeasurableSet.univ (DotCMCompact.SignedSource.input_finite _ (zero_lt_one.trans α.property.1) hf)
  have hsep : ∀ G : Mild.Source, ∀ᵐ ω ∂P,
      (∫ x, G.g x * realD d ω x ∂slab 0 1) =
        inner ℝ (observe 0 1 G) (M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω)) := by
    intro G
    obtain ⟨hg,hdual⟩ := op.spacetime hc hc' hi G
    obtain ⟨I,hI,hJ⟩ := hread _ hg
    have hs := Tail.Jump.scalarize hM (DotCMCompact.SignedSource.input_pred p) MeasurableSet.univ
      (DotCMCompact.SignedSource.input_finite α.val (zero_lt_one.trans α.property.1) hf) (observe 0 1 G)
    rw [scalar_input] at hs
    filter_upwards [integrate_density hc hc' hd hm G,hdual,hJ,hI.unique hs,hS] with ω hw he hJ' hu hS'
    have he' : (∫ s in Ioc (0:ℝ) 1, (pair (X s.toNNReal ω) (G.slice s) -
      pair (Y s.toNNReal ω) (G.slice s))) = J (G.potential 1) ω := by
      simpa only [NNReal.coe_one] using he.2
    rw [hw,he',hJ',hu 1,inner_add_right,DotCMCompact.SignedSource.source_dual (S ω) hS' G]
    rfl
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,separateLp hm hsep] with ω hw he
  exact ⟨hw,Lp.ext (hw.coeFn_toLp.trans he)⟩

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.stable_mild

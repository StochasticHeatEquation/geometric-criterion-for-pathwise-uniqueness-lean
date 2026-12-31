import L08Compact.SignedWhiteNoise14
import L08Compact.SignedStableMass14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Tail Unified.Theory15.AfterCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a d : ℝ≥0 → Ω → ℝ → ℝ}
    {X Y : Paths.Process Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

/-- The original weak Gaussian equation on the unit time window,
with sqrt 2 normalization already in WhiteInput.noise. -/
def WeakWhiteSigned (h : WhiteInput W (Tail.window 0 1 a))
    (X Y : Paths.Process Ω) (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) : Prop :=
  ∀ f : ℝ → ℝ, IsTest f →
    ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), pair (X t ω) f - pair (Y t ω) f =
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), (drift X f ω r - drift Y f ω r)) +
        h.noise t (fun z => f z.2) ω + sourceTest S (block 0 t f) ω

theorem WhiteInput.linear (h : WhiteInput W (Tail.window 0 1 a))
    (hS : Measurable (fun ω => (S ω).toMeasure)) :
    Linear P (fun f ω => h.noise 1 f ω + sourceTest S f ω) := by
  constructor
  · filter_upwards [h.noise_zero 1] with ω hw
    simp [sourceTest,hw]
  · intro f g hf hg
    filter_upwards [h.noise_add hf hg 1] with ω hw
    change h.noise 1 (f+g) ω + sourceTest S (f+g) ω =
      h.noise 1 f ω + sourceTest S f ω + (h.noise 1 g ω + sourceTest S g ω)
    rw [hw,Pi.add_apply]
    unfold sourceTest
    simp only [Pi.add_apply]
    rw [integral_add (source_integrable S hf ω) (source_integrable S hg ω)]
    ring
  · intro f g B hm hb hg hl
    have ht := h.noise_limit hm hb hg hl 1
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω => h.noise 1 (f n) ω + sourceTest S (f n) ω) P :=
      (((h.noise_adapted ⟨hm n,B,hb n⟩ 1).mono (F.le 1) le_rfl).add
        (source_meas S hS ⟨hm n,B,hb n⟩)).aestronglyMeasurable
    apply (exists_seq_tendstoInMeasure_atTop_iff hmeas).mpr
    intro ns hns
    obtain ⟨ns',hns',ha⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns',hns',?_⟩
    filter_upwards [ha] with ω hw
    exact hw.add ((source_limit S hm hb hl ω).comp (hns.tendsto_atTop.comp hns'.tendsto_atTop))

theorem WhiteInput.signed_operator (h : WhiteInput W (Tail.window 0 1 a))
    (hS : Measurable (fun ω => (S ω).toMeasure))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hw : WeakWhiteSigned h X Y S) :
    SignedOperator P X Y 1 (fun f ω => h.noise 1 f ω + sourceTest S f ω) := by
  refine ⟨h.linear hS,?_⟩
  intro s t hst ht f hf
  filter_upwards [hc,hc',hw f hf,h.noise_block hst ht hf] with ω hω hω' he hJ
  have hix := drift_integrable hω hf t
  have hiy := drift_integrable hω' hf t
  have hsub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have hsub' : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)
  have hxt := hix.mono_set hsub
  have hyt := hiy.mono_set hsub
  have hxs := hix.mono_set hsub'
  have hys := hiy.mono_set hsub'
  refine ⟨hxt,hyt,?_⟩
  have hdt := he t ht
  have hds := he s (hst.trans ht)
  rw [integral_sub hix hiy] at hdt
  rw [integral_sub hxs hys] at hds
  have hu := Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hx := setIntegral_union (s:=Ioc (0:ℝ) s) (t:=Ioc (s:ℝ) t)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc hxs hxt
  have hy := setIntegral_union (s:=Ioc (0:ℝ) s) (t:=Ioc (s:ℝ) t)
    (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc hys hyt
  rw [hu] at hx hy
  have hsrc : sourceTest S (block 0 t f) ω =
      sourceTest S (block 0 s f) ω + sourceTest S (block s t f) ω := by
    rw [← block_split hst f]
    unfold sourceTest
    simp only [Pi.add_apply]
    exact integral_add (source_integrable S (good_block 0 s hf) ω)
      (source_integrable S (good_block s t hf) ω)
  change pair (X t ω) f - pair (Y t ω) f = _ + (h.noise 1 (block s t f) ω + sourceTest S (block s t f) ω)
  rw [hJ,Pi.sub_apply]
  linarith

theorem scalar_white_input (a : ℝ≥0 → Ω → ℝ → ℝ) (G : Mild.Source) :
      (fun s ω y => inner ℝ (observe 0 1 G)
        (Tail.window 0 1 (DotCMCompact.SignedSource.noiseInput a) s ω y)) =
      testedCoeff (Tail.window 0 1 a) (G.potential 1) := by
  funext s ω y
  by_cases hs : s ∈ Ioc (0:ℝ≥0) 1
  · simp only [Tail.window,if_pos hs,testedCoeff,DotCMCompact.SignedSource.noiseInput,inner_smul_right]
    rw [Unified.Theory15.AfterCut.atom_pair G (show (0:ℝ≥0) ≤ s from bot_le) y,
      Conv.atom_pair G 1 s y hs.1]
    ring
  · simp [Tail.window,hs,testedCoeff]

theorem white_mild (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 a ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω)
    (hd : LeftDensity P X Y d)
    (hm : ∀ᵐ ω ∂P, MemLp (realD d ω) 2 (slab 0 1))
    (hS : ∀ᵐ ω ∂P, ∀ᵐ q ∂(S ω).toMeasure, 0 < q.1)
    (hSm : Measurable (fun ω => (S ω).toMeasure))
    (hs : WeakWhiteSigned (white_window W p hf) X Y S) :
    ∃ M, Tail.Walsh W (basis 0 1) (DotCMCompact.SignedSource.input_pred p)
      (DotCMCompact.SignedSource.input_finite 2 (by norm_num) hf) M ∧
      ∀ᵐ ω ∂P, ∃ h : MemLp (realD d ω) 2 (slab 0 1),
        h.toLp (realD d ω) = M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω) := by
  let h := white_window W p hf
  have op := h.signed_operator hSm hc hc' hs
  obtain ⟨M,hM⟩ := Tail.walsh_exists (basis 0 1) W (DotCMCompact.SignedSource.input_pred p)
    (DotCMCompact.SignedSource.input_finite 2 (by norm_num) hf)
  have hsep : ∀ G : Mild.Source, ∀ᵐ ω ∂P,
      (∫ x, G.g x * realD d ω x ∂slab 0 1) =
        inner ℝ (observe 0 1 G) (M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω)) := by
    intro G
    obtain ⟨hg,hdual⟩ := op.spacetime hc hc' hi G
    have hs' := hM.scalarize (observe 0 1 G)
    rw [scalar_white_input] at hs'
    obtain ⟨hp,hl,heq⟩ := hs'
    filter_upwards [integrate_density hc hc' hd hm G,hdual,heq,hS] with ω hw he hJ hS'
    have he' : (∫ s in Ioc (0:ℝ) 1, (pair (X s.toNNReal ω) (G.slice s) -
      pair (Y s.toNNReal ω) (G.slice s))) = h.noise 1 (G.potential 1) ω +
        sourceTest S (G.potential 1) ω := by
      simpa only [NNReal.coe_one] using he.2
    rw [hw,he',inner_add_right,DotCMCompact.SignedSource.source_dual (S ω) hS' G,hJ 1]
    simp only [WhiteInput.noise,dite_eq_left hg,sourceTest]
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,separateLp hm hsep] with ω hw he
  exact ⟨hw,Lp.ext (hw.coeFn_toLp.trans he)⟩

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.white_mild

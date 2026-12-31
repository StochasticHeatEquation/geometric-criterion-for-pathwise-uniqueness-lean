import JointTransport.KernelBox

/- Fixed-control, fixed-limit formulation. The restriction to integer
levels is removed after passage to the limit. The spectral ratio is not
a hypothesis on the input sequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

open Theory06.Vague (transform)

def weightedError (Φ : FM → ℝ) (k c u : ℝ) (w : Pair.{v} i γ L) :=
  ∫ a, |Φ (zoomed k u w.X a) - c * Φ (zoomed k u w.U a)| ∂w.P

def localSup (Φ : FM → ℝ) (k s t c : ℝ) (w : Pair.{v} i γ L) :=
  sSup ((fun u => weightedError Φ k c u w) '' Icc s t)

theorem uniformError.to_supremum {w : ℕ → Pair.{v} i γ L}
    (h : uniformError Φ k t w) (hs : s ∈ Ioo (0:ℝ) t) :
    Tendsto (fun n => localSup Φ k s t (ratio Φ (w n)) (w n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε)] with n hn
  let f (u : ℝ) := weightedError Φ k (ratio Φ (w n)) u (w n)
  have b : ∀ y ∈ f '' Icc s t, y ≤ ε/2 := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hn u ⟨hs.1.le.trans hu.1,hu.2⟩).le
  have hs' : f s ∈ f '' Icc s t := mem_image_of_mem _ ⟨le_rfl,hs.2.le⟩
  have lp : 0 ≤ f s := integral_nonneg fun _ => abs_nonneg _
  have hp : 0 ≤ sSup (f '' Icc s t) := lp.trans (le_csSup ⟨ε/2,b⟩ hs')
  change dist (sSup (f '' Icc s t)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact (csSup_le ⟨_,hs'⟩ b).trans_lt (half_lt_self hε)

def fixedControlOnLevels (i : Option Stable.Index) (γ L k t : ℝ)
    (Φ : FM → ℝ) (G : Measure ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) t, ∀ (p : ℕ → Pair.{v} i γ L) (Q : ℕ → ProbabilityMeasure Slice)
    (R : ProbabilityMeasure Slice) (c : ℕ → ℝ) (d : ℝ),
    (∀ n, records k s (p n) (Q n)) → 0 < d → Tendsto c atTop (𝓝 d) →
    Tendsto (fun n => localSup Φ k s t (c n) (p n)) atTop (𝓝 0) →
    Tendsto Q atTop (𝓝 R) →
    ∀ f, control f → ∀ m : ℕ, ∀ᵐ z ∂(R : Measure Slice),
      z.2.1 ≤ (m:ℝ) → z.2.2 ≤ (m:ℝ) →
      G (density (transform γ f (read z.1.1))) =
        d * G (density (transform γ f (read z.1.2)))

theorem fixedControlOnLevels.to_absorbed (h : fixedControlOnLevels.{v} i γ L k t Φ G) :
    absorbedInput.{v} i γ L k t Φ G := by
  intro s hs p Q R d recQ hd rat unif lim
  refine ⟨limiting_levels recQ lim,?_⟩
  intro f hf
  have he := h s hs p Q R (fun n => ratio Φ (p n)) d recQ hd rat
    (unif.to_supremum hs) lim f hf
  filter_upwards [ae_all_iff.mpr he] with z hz
  obtain ⟨m,hm⟩ := exists_nat_gt (max z.2.1 z.2.2)
  exact hz m ((le_max_left _ _).trans hm.le) ((le_max_right _ _).trans hm.le)

theorem fixedControlOnLevels.change_extension {H : Measure ℝ → ℝ}
    (h : fixedControlOnLevels.{v} i γ L k t Φ G) (hg : γ < 1)
    (e : Extends Φ G) (d : Extends Φ H) :
    fixedControlOnLevels.{v} i γ L k t Φ H := by
  intro s hs p Q R c b recQ hb rat unif lim f hf m
  have he := h s hs p Q R c b recQ hb rat unif lim f hf m
  filter_upwards [limiting_levels recQ lim,he] with z hz eq
  intro h1 h2
  have l := transform_level hg hz.1 hf.1.continuous.measurable.aemeasurable
    (ae_of_all _ hf.2.2)
  have r := transform_level hg hz.2 hf.1.continuous.measurable.aemeasurable
    (ae_of_all _ hf.2.2)
  letI := Theory06.Vague.density_finite l.1
  letI := Theory06.Vague.density_finite r.1
  rw [extensions_agree d e l.2,extensions_agree d e r.2]
  exact eq h1 h2

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.uniformError.to_supremum
#print axioms Unified.JointTransport.Rigidity.uniformError.to_supremum
#check @Unified.JointTransport.Rigidity.fixedControlOnLevels.to_absorbed
#print axioms Unified.JointTransport.Rigidity.fixedControlOnLevels.to_absorbed
#check @Unified.JointTransport.Rigidity.fixedControlOnLevels.change_extension
#print axioms Unified.JointTransport.Rigidity.fixedControlOnLevels.change_extension

import L42RCommon

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
open Unified.AbsorbedSpectral (RawPair GlobalRecords)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic RawPair.m RawPair.pr RawPair.rc RawPair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}

/-- The two densities and heat moments are read on the same sample.
Changing measurable representatives cannot alter their joint law. -/
theorem common_records_unique {w : RawPair.{v} i γ}
    {Q S : ProbabilityMeasure Slice}
    (q : GlobalRecords k s w Q) (r : GlobalRecords k s w S) : Q = S := by
  obtain ⟨x,_,hx,ex⟩ := q
  obtain ⟨y,_,hy,ey⟩ := r
  have hxy : x =ᵐ[w.P] y := by
    filter_upwards [ex,ey] with a exa eya
    exact Prod.ext
      (Prod.ext
        (Unified.AbsorbedSpectral.profileCode_inj
          (congrArg Theory06.Vague.code (exa.1.trans eya.1.symm)))
        (Unified.AbsorbedSpectral.profileCode_inj
          (congrArg Theory06.Vague.code (exa.2.1.trans eya.2.1.symm))))
      (Prod.ext (exa.2.2.1.trans eya.2.2.1.symm) (exa.2.2.2.trans eya.2.2.2.symm))
  exact Subtype.ext (hx.symm.trans ((Measure.map_congr hxy).trans hy))

/-- A prescribed weak limit on any fixed integer window. Neither
a tightness assumption nor a choice of a canonical record is required. -/
theorem common_noise_cut_limit (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (w : ℕ → RawPair.{v} i γ)
    (hbox : ∀ n, inBox L (w n).μ ∧ inBox L (w n).ν)
    (hd : Tendsto (fun n => commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ t (w n))
      atTop (𝓝 0)) (hs : s ∈ Ioo (0:ℝ) t) {m : ℕ}
    {Q : ℕ → ProbabilityMeasure Slice}
    (hQ : ∀ n, GlobalRecords (powerIndex (orderedAlpha i) γ) s (w n) (Q n))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {U : ProbabilityMeasure (Cut m)}
    (lim : Tendsto (fun n => (Q (j n)).map (project m)) atTop (𝓝 U)) :
    Diagonal U := by
  obtain ⟨S,hS,tight,supp⟩ := common_noise_full_limit hg e loc hl ht w hbox hd s hs
  have he : Q = S := funext fun n => common_records_unique (hQ n) (hS n)
  subst Q
  apply rigid_limit_diagonal (Q := S) (j := j) lim
  obtain ⟨u,R,hu,limR⟩ := tight j hj
  refine ⟨u,R,hu,limR,?_⟩
  have ds := supp (j ∘ u) (hj.comp hu.tendsto_atTop) R limR
  apply project_diagonal
  filter_upwards [ds] with z hz
  rw [hz.2.2]

/-- Time and integer windows as used in the slab application, with
the unmodified raw solution data and no free compactness input. -/
theorem common_noise_slab_401 (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) :
    (∀ w : RawPair.{v} i γ, inBox L w.μ → inBox L w.ν →
      0 ≤ commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ (401/402) w) ∧
    ∀ w : ℕ → RawPair.{v} i γ, (∀ n, inBox L (w n).μ ∧ inBox L (w n).ν) →
      Tendsto (fun n => commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ (401/402) (w n))
        atTop (𝓝 0) →
      ∀ m : ℕ, Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) (401/402), ∫ y in window m,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) := by
  have ht : (401/402:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨fun w hx hy => D_nonneg hg e hl ht (boxPair hl w hx hy),?_⟩
  intro w hbox hd m
  exact rigid_full_to_slab hg e loc hl ht
    (fun n => boxPair hl (w n) (hbox n).1 (hbox n).2) hd (window m) isCompact_Icc

end Unified.JointTransport.Rigidity
end

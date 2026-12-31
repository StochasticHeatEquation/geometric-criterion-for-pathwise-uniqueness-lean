import RigidClosure.PaperRigidity
import RigidClosure.WeakBoxSequences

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

/-- Fixed limiting law of the two full profiles and two heat moments.
Only the ratios may be refined. The prescribed law R is kept. -/
theorem rigid_prescribed_limit (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) t) (p : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (p n)) atTop (𝓝 0))
    (Q : ℕ → ProbabilityMeasure Slice)
    (recQ : ∀ n, records (powerIndex (orderedAlpha i) γ) s (p n) (Q n))
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) (R : ProbabilityMeasure Slice)
    (lim : Tendsto (fun n => Q (j n)) atTop (𝓝 R)) :
    ∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2 ∧
      read z.1.1 =ᵐ[volume] read z.1.2 := by
  obtain ⟨c,u,hc,hu,hcu,herr⟩ :=
    rigid_martingale_pair_subsequence hg e hl ht (p ∘ j) (hd.comp hj)
  obtain ⟨lev,ids⟩ := absorbed_input_actual (L := L) hg e loc.charts ht s hs
    ((p ∘ j) ∘ u) ((Q ∘ j) ∘ u) R c (fun n => recQ _) hc hcu herr
    (lim.comp hu.tendsto_atTop)
  have d := rigid_absorbed_diagonal (chartValue_extends e loc.charts).toExtension hg.2 hc
    (fun z : Slice => read z.1.1) (fun z => read z.1.2)
    (fun z => z.2.1) (fun z => z.2.2) lev ids
  filter_upwards [lev,d] with z hz dz
  exact ⟨hz.1,hz.2,dz⟩

/-- In particular there is one sequence of records per time, before
any choice of a compact spatial window or a converging subsequence. -/
theorem rigid_full_slices (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (p : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (p n)) atTop (𝓝 0)) :
    ∀ s ∈ Ioo (0:ℝ) t, ∃ Q : ℕ → ProbabilityMeasure Slice,
      (∀ n, records (powerIndex (orderedAlpha i) γ) s (p n) (Q n)) ∧
      (∀ j : ℕ → ℕ, Tendsto j atTop atTop →
        ∃ (u : ℕ → ℕ) (R : ProbabilityMeasure Slice),
          StrictMono u ∧ Tendsto (fun n => Q (j (u n))) atTop (𝓝 R)) ∧
      ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ R : ProbabilityMeasure Slice,
        Tendsto (fun n => Q (j n)) atTop (𝓝 R) →
        ∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2 ∧
          read z.1.1 =ᵐ[volume] read z.1.2 := by
  intro s hs
  obtain ⟨Q,recQ,tight⟩ := compactSlices_of_marginals hg ht
    (fun _ hs => box_marginals_actual i γ hl hs) p s hs
  exact ⟨Q,recQ,tight,rigid_prescribed_limit hg e loc hl ht hs p hd Q recQ⟩

theorem rigid_full_to_slab (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (p : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => D Φ (powerIndex (orderedAlpha i) γ) ρ t (p n)) atTop (𝓝 0))
    (I : Set ℝ) (hI : IsCompact I) :
    Tendsto (fun n => slabMean t I (p n)) atTop (𝓝 0) := by
  apply rigid_slice_discrepancy (k := powerIndex (orderedAlpha i) γ) hg ht hI p
  intro s hs
  obtain ⟨Q,recQ,tight,supp⟩ := rigid_full_slices hg e loc hl ht p hd s hs
  refine ⟨Q,recQ,fun m j hj => ?_⟩
  obtain ⟨u,R,hu,lim⟩ := tight j hj
  have d := supp (j ∘ u) (hj.comp hu.tendsto_atTop) R lim
  exact ⟨u,R.map (project m),hu,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ R lim (project_cont m),
    project_diagonal (d.mono fun _ hz => hz.2.2) m⟩

end Unified.JointTransport.Rigidity
end

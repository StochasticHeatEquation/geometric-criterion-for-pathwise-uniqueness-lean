import JointTransport.Bands
import JointTransport.Ratio

/- The full law is taken on local-L¹ profiles and the two actual Y readings.
The projection argument never reselects the limit law for a new control. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density)

universe v
scoped instance blocksCountable : SecondCountableTopology (∀ n, Band n) := inferInstance
scoped instance profileCountable : SecondCountableTopology Profile :=
  (show Topology.IsInducing (fun p : Profile => p.val) from ⟨rfl⟩).secondCountableTopology
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

def zoomed {Ω : Type*} (k s : ℝ) (X : Paths.Process Ω) (a : Ω) :=
  focus (1-s) k 0 (X s.toNNReal a)

def records (k s : ℝ) (w : Pair.{v} i γ L) (Q : ProbabilityMeasure Slice) : Prop :=
  ∃ x : w.Ω → Slice, Measurable x ∧ w.P.map x = (Q : Measure Slice) ∧
    ∀ᵐ a ∂w.P,
      density (read (x a).1.1) = (zoomed k s w.X a : Measure ℝ) ∧
      density (read (x a).1.2) = (zoomed k s w.U a : Measure ℝ) ∧
      (x a).2.1 = moment (zoomed k s w.X a) 128 ∧
      (x a).2.2 = moment (zoomed k s w.U a) 128

/-- Sequence form of the compactness input, after pairing the two marginals. -/
def compactSlices (k t : ℝ) (w : ℕ → Pair.{v} i γ L) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) t, ∃ Q : ℕ → ProbabilityMeasure Slice,
    (∀ n, records k s (w n) (Q n)) ∧
    ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∃ (r : ℕ → ℕ) (R : ProbabilityMeasure Slice),
      StrictMono r ∧ Tendsto (fun n => Q (j (r n))) atTop (𝓝 R)

structure Extends (Φ : FM → ℝ) (G : Measure ℝ → ℝ) : Prop extends Extension G where
  agree : ∀ μ : FM, G μ = Φ μ

/-- An explicit, still required upstream input. Its conclusion is for
one deterministic control, with no simultaneous probability-one event. -/
def absorbedInput (i : Option Stable.Index) (γ L k t : ℝ) (Φ : FM → ℝ)
    (G : Measure ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) t, ∀ (p : ℕ → Pair.{v} i γ L) (Q : ℕ → ProbabilityMeasure Slice)
    (R : ProbabilityMeasure Slice) (c : ℝ),
    (∀ n, records k s (p n) (Q n)) → 0 < c →
    Tendsto (fun n => ratio Φ (p n)) atTop (𝓝 c) → uniformError Φ k t p →
    Tendsto Q atTop (𝓝 R) →
    (∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2) ∧
    ∀ f, control f → ∀ᵐ z ∂(R : Measure Slice),
      identityAt G γ c f (read z.1.1) (read z.1.2)

def Diagonal {m : ℕ} (R : ProbabilityMeasure (Cut m)) :=
  ∀ᵐ z ∂(R : Measure (Cut m)), z.1 = z.2

theorem project_diagonal {R : ProbabilityMeasure Slice}
    (d : ∀ᵐ z ∂(R : Measure Slice), read z.1.1 =ᵐ[volume] read z.1.2) (m : ℕ) :
    Diagonal (R.map (project m)) := by
  change ∀ᵐ z ∂(R : Measure Slice).map (project m), z.1 = z.2
  apply (ae_map_iff (project_cont m).measurable.aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_snd)).mpr
  filter_upwards [d] with z hz
  apply Lp.ext
  have he : read z.1.1 =ᵐ[bandMeasure m] read z.1.2 := ae_restrict_of_ae hz
  exact (read_cut z.1.1 m).trans (he.trans (read_cut z.1.2 m).symm)

theorem uniformError.subseq {w : ℕ → Pair.{v} i γ L}
    (hu : uniformError Φ k t w) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    uniformError Φ k t (w ∘ j) :=
  fun ε he => hj.eventually (hu ε he)

theorem diagonal_subsequence (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (ext : Extends Φ G)
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) t)
    (w : ℕ → Pair.{v} i γ L)
    (hd : Tendsto (fun n => loss Φ (powerIndex (orderedAlpha i) γ) ρ t (w n)) atTop (𝓝 0))
    (abs : absorbedInput.{v} i γ L (powerIndex (orderedAlpha i) γ) t Φ G)
    (Q : ℕ → ProbabilityMeasure Slice)
    (recQ : ∀ n, records (powerIndex (orderedAlpha i) γ) s (w n) (Q n))
    (tight : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∃ (r : ℕ → ℕ) (R : ProbabilityMeasure Slice),
      StrictMono r ∧ Tendsto (fun n => Q (j (r n))) atTop (𝓝 R))
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) :
    ∃ (l : ℕ → ℕ) (R : ProbabilityMeasure Slice), StrictMono l ∧
      Tendsto (fun n => Q (j (l n))) atTop (𝓝 R) ∧ ∀ m, Diagonal (R.map (project m)) := by
  obtain ⟨c,u,hc,hu,hcu,herr⟩ :=
    rigid_martingale_pair_subsequence hg e hl ht (w ∘ j) (hd.comp hj)
  obtain ⟨r,R,hr,lim⟩ := tight (j ∘ u) (hj.comp hu.tendsto_atTop)
  obtain ⟨levels,ids⟩ := abs s hs (((w ∘ j) ∘ u) ∘ r) ((Q ∘ (j ∘ u)) ∘ r) R c
    (fun n => recQ _) hc (hcu.comp hr.tendsto_atTop) (herr.subseq hr.tendsto_atTop) lim
  have d := rigid_absorbed_diagonal ext.toExtension hg.2 hc
    (fun z : Slice => read z.1.1) (fun z => read z.1.2)
    (fun z => z.2.1) (fun z => z.2.2) levels ids
  exact ⟨u ∘ r,R,hu.comp hr,lim,project_diagonal d⟩

/-- A preselected weak limit on a compact window has not been changed
by first extracting the ratios and then all windows and both Y coordinates. -/
theorem rigid_limit_diagonal {Q : ℕ → ProbabilityMeasure Slice} {m : ℕ}
    {j : ℕ → ℕ} {U : ProbabilityMeasure (Cut m)}
    (lim : Tendsto (fun n => (Q (j n)).map (project m)) atTop (𝓝 U))
    (refineQ : ∃ (l : ℕ → ℕ) (R : ProbabilityMeasure Slice), StrictMono l ∧
      Tendsto (fun n => Q (j (l n))) atTop (𝓝 R) ∧ ∀ m, Diagonal (R.map (project m))) :
    Diagonal U := by
  obtain ⟨l,R,hl,rt,diag⟩ := refineQ
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ R rt (project_cont m)
  have eq : U = R.map (project m) := tendsto_nhds_unique (lim.comp hl.tendsto_atTop) ht
  exact eq.symm ▸ diag m

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.project_diagonal
#print axioms Unified.JointTransport.Rigidity.project_diagonal
#check @Unified.JointTransport.Rigidity.diagonal_subsequence
#print axioms Unified.JointTransport.Rigidity.diagonal_subsequence
#check @Unified.JointTransport.Rigidity.rigid_limit_diagonal
#print axioms Unified.JointTransport.Rigidity.rigid_limit_diagonal

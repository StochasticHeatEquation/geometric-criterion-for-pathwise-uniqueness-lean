import JointTransport.ProfileLimits
import Mathlib.MeasureTheory.Measure.Prokhorov

/- Joint compactness uses only the one-solution density and heat-coordinate
estimates. No coupling of the two coordinates is changed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

section Joint

variable {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)]
    {E H : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    {P : ∀ n, Measure (Ω n)} {x : ∀ n, Ω n → E} {y : ∀ n, Ω n → H}

def compactValues (P : ∀ n, Measure (Ω n)) (x : ∀ n, Ω n → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧
    ∀ n, P n (x n ⁻¹' Kᶜ) ≤ ε

theorem compactValues.of_tight (mx : ∀ n, Measurable (x n))
    (h : IsTightMeasureSet (range fun n => (P n).map (x n))) : compactValues P x := by
  intro ε hε
  obtain ⟨K,hK,b⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
  refine ⟨K,hK,fun n => ?_⟩
  have hn : (P n).map (x n) Kᶜ ≤ ε := b _ (mem_range_self n)
  rwa [Measure.map_apply (mx n) hK.isClosed.measurableSet.compl] at hn

theorem compactValues.prod (hx : compactValues P x) (hy : compactValues P y) :
    compactValues P (fun n a => (x n a,y n a)) := by
  intro ε hε
  have hp : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨C,hC,b⟩ := hx _ hp
  obtain ⟨D,hD,d⟩ := hy _ hp
  refine ⟨C ×ˢ D,hC.prod hD,fun n => ?_⟩
  have sub : (fun a => (x n a,y n a)) ⁻¹' (C ×ˢ D)ᶜ ⊆
      (x n ⁻¹' Cᶜ) ∪ (y n ⁻¹' Dᶜ) := by
    intro a ha
    by_cases h : x n a ∈ C
    · exact Or.inr fun g => ha ⟨h,g⟩
    · exact Or.inl h
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (b n) (d n)).trans (ENNReal.add_halves ε).le))

theorem compactValues.subsequences [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] (mx : ∀ n, Measurable (x n))
    (hx : compactValues P x) (Q : ℕ → ProbabilityMeasure E)
    (he : ∀ n, (P n).map (x n) = (Q n : Measure E)) (j : ℕ → ℕ) :
    ∃ (r : ℕ → ℕ) (R : ProbabilityMeasure E),
      StrictMono r ∧ Tendsto (fun n => Q (j (r n))) atTop (𝓝 R) := by
  have h : IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range Q} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨K,hK,b⟩ := hx ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    rw [← he n,Measure.map_apply (mx n) hK.isClosed.measurableSet.compl]
    exact b n
  have hc : IsCompact (closure (range Q)) := isCompact_closure_of_isTightMeasureSet h
  obtain ⟨R,_,r,hr,lim⟩ := hc.tendsto_subseq
    (x:=fun n => Q (j n)) (fun n => subset_closure (mem_range_self (j n)))
  exact ⟨r,R,hr,lim⟩

end Joint

def stateRecord {Ω : Type v} (k s : ℝ) (X : Paths.Process Ω) (a : Ω) :=
  moment (zoomed k s X a) 128

/-- Single-solution formulation of the two marginal conclusions in
box-density-tightness. The underlying space may vary with n. -/
def boxMarginals (i : Option Stable.Index) (γ L k s : ℝ) : Prop :=
  ∀ (Ω : ℕ → Type v) [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [pr : ∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Filtration ℝ≥0 (m n)) [rc : ∀ n, (F n).IsRightContinuous]
    [ic : ∀ n, (F n).IsComplete (P n)]
    (μ : ℕ → FM) (X : ∀ n, Paths.Process (Ω n)) (u : ∀ n, Paths.Field (Ω n)),
    (∀ n, inBox L (μ n)) →
    (∀ n, sameDriver i γ (P n) (F n) (μ n) (μ n) (X n) (X n) (u n) (u n)) →
    ∃ x : ∀ n, Ω n → Profile,
      (∀ n, Measurable (x n)) ∧
      (∀ n, ∀ᵐ a ∂P n, density (read (x n a)) = (zoomed k s (X n) a : Measure ℝ)) ∧
      IsTightMeasureSet (range fun n => (P n).map (x n)) ∧
      IsTightMeasureSet (range fun n => (P n).map (stateRecord k s (X n)))

theorem Pair.self_drivers (w : Pair.{v} i γ L) :
    sameDriver i γ w.P w.F w.μ w.μ w.X w.X w.u w.u ∧
    sameDriver i γ w.P w.F w.ν w.ν w.U w.U w.v w.v := by
  have h := w.common
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := h
    exact ⟨⟨W,hx,hx⟩,⟨W,hy,hy⟩⟩
  | some a =>
    obtain ⟨D,hx,hy⟩ := h
    exact ⟨⟨D,hx,hx⟩,⟨D,hy,hy⟩⟩

theorem pair_records_compact (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : boxMarginals.{v} i γ L k s) (w : ℕ → Pair.{v} i γ L) :
    ∃ Q : ℕ → ProbabilityMeasure Slice,
      (∀ n, records k s (w n) (Q n)) ∧
      ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∃ (r : ℕ → ℕ) (R : ProbabilityMeasure Slice),
        StrictMono r ∧ Tendsto (fun n => Q (j (r n))) atTop (𝓝 R) := by
  let Ω (n : ℕ) := (w n).Ω
  let P (n : ℕ) : Measure (Ω n) := (w n).P
  let F (n : ℕ) := (w n).F
  obtain ⟨x,mx,ex,tx,ty⟩ := h Ω P F (fun n => (w n).μ) (fun n => (w n).X)
    (fun n => (w n).u) (fun n => (w n).left) (fun n => (w n).self_drivers.1)
  obtain ⟨u,mu,eu,tu,tv⟩ := h Ω P F (fun n => (w n).ν) (fun n => (w n).U)
    (fun n => (w n).v) (fun n => (w n).right) (fun n => (w n).self_drivers.2)
  let y (n : ℕ) := stateRecord k s (w n).X
  let z (n : ℕ) := stateRecord k s (w n).U
  have my (n : ℕ) : Measurable (y n) :=
    (moment_meas (by norm_num : (0:ℝ) < 128)).comp
      ((focus_meas _ _ _).comp (((marginals hg (w n).common).1.1.adapted _).mono
        ((w n).F.le _) le_rfl))
  have mz (n : ℕ) : Measurable (z n) :=
    (moment_meas (by norm_num : (0:ℝ) < 128)).comp
      ((focus_meas _ _ _).comp (((marginals hg (w n).common).2.1.adapted _).mono
        ((w n).F.le _) le_rfl))
  let f (n : ℕ) (a : Ω n) : Slice := ((x n a,u n a),y n a,z n a)
  have mf (n) : Measurable (f n) :=
    ((mx n).prodMk (mu n)).prodMk ((my n).prodMk (mz n))
  have tight : compactValues P f :=
    ((compactValues.of_tight mx tx).prod (compactValues.of_tight mu tu)).prod
      ((compactValues.of_tight my ty).prod (compactValues.of_tight mz tv))
  let Q : ℕ → ProbabilityMeasure Slice := fun n => ⟨(P n).map (f n),
    (Measure.isProbabilityMeasure_map_iff (mf n).aemeasurable).mpr (w n).pr⟩
  refine ⟨Q,?_,fun j _ => tight.subsequences mf Q (fun _ => rfl) j⟩
  intro n
  refine ⟨f n,mf n,rfl,?_⟩
  filter_upwards [ex n,eu n] with a ha hb
  exact ⟨ha,hb,rfl,rfl⟩

theorem compactSlices_of_marginals (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (h : ∀ s ∈ Ioo (0:ℝ) 1, boxMarginals.{v} i γ L k s) :
    ∀ w : ℕ → Pair.{v} i γ L, compactSlices k t w :=
  fun w s hs => pair_records_compact hg (h s ⟨hs.1,hs.2.trans ht.2⟩) w

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.compactValues.of_tight
#print axioms Unified.JointTransport.Rigidity.compactValues.of_tight
#check @Unified.JointTransport.Rigidity.compactValues.prod
#print axioms Unified.JointTransport.Rigidity.compactValues.prod
#check @Unified.JointTransport.Rigidity.compactValues.subsequences
#print axioms Unified.JointTransport.Rigidity.compactValues.subsequences
#check @Unified.JointTransport.Rigidity.Pair.self_drivers
#print axioms Unified.JointTransport.Rigidity.Pair.self_drivers
#check @Unified.JointTransport.Rigidity.pair_records_compact
#print axioms Unified.JointTransport.Rigidity.pair_records_compact
#check @Unified.JointTransport.Rigidity.compactSlices_of_marginals
#print axioms Unified.JointTransport.Rigidity.compactSlices_of_marginals

import SHEUnified.CanonicalMeasure

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SHEUnified

variable {Ω Z E M : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace E]
    [MeasurableSpace M] [StandardBorelSpace M] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Poisson law transfers to an explicit measurable decoder.
We compare each finite joint count law and do not presume that a
pointwise property of arbitrary sample spaces pushes forward. -/
theorem poisson_law_of_decoder {μ : Measure E} {N : Ω → Measure E}
    {R : Ω → Z} {D : Z → Measure E} (law : PoissonLaw P μ N)
    (mr : Measurable R) (md : Measurable D) (eq : N =ᵐ[P] D ∘ R) :
    PoissonLaw (P.map R) μ D := by
  letI : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply mr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have mc (B : Set E) (mb : MeasurableSet B) : Measurable (fun z => D z B) :=
    (Measure.measurable_coe mb).comp md
  have push (B : Set E) (mb : MeasurableSet B) :
      (P.map R).map (fun z => D z B) = P.map (fun ω => N ω B) := by
    rw [Measure.map_map (mc B mb) mr]
    exact Measure.map_congr (eq.symm.mono fun _ h => congrArg (fun ν : Measure E => ν B) h)
  refine ⟨fun B mb _ => mc B mb,fun B mb fb => (push B mb).trans (law.poisson B mb fb),?_⟩
  intro n B mb fb hd
  have hm : Measurable (fun z i => D z (B i)) :=
    measurable_pi_iff.mpr fun i => mc (B i) (mb i)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mc (B i) (mb i)).aemeasurable)).mpr
  rw [Measure.map_map hm mr]
  have he : (fun ω i => D (R ω) (B i)) =ᵐ[P] (fun ω i => N ω (B i)) :=
    eq.symm.mono fun _ h => congrArg (fun ν : Measure E => fun i => ν (B i)) h
  refine (Measure.map_congr he).trans ?_
  rw [(law.increments n B mb fb hd).map_fun_eq_pi_map
    (fun i => (law.measurable (B i) (mb i) (fb i)).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (push (B i) (mb i)).symm)

variable {η : Measure M} [SigmaFinite η] {N : Ω → Measure (ℝ × M)}

theorem restrict_positive_poisson (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N)
    (v : ℝ) :
    PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η)
      (fun ω => (N ω).restrict (Ioc 0 v ×ˢ univ)) := by
  have mw : MeasurableSet (Ioc 0 v ×ˢ (univ : Set M)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have h := poisson_law_restrict law mw
  have dom : Ioc 0 v ⊆ Ioi (0 : ℝ) := fun _ hp => hp.1
  rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict_of_subset dom] at h
  exact h

/-- A single standard Borel record also reconstructs the entire
positive-time input. Thus no measurability or factorisation of the
construction through a fixed deterministic cutoff has to be assumed. -/
theorem positive_poisson_record (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N) :
    ∃ (R : Ω → ℕ → ChainCode) (D : (ℕ → ChainCode) → Measure (ℝ × M)),
      Measurable R ∧ Measurable D ∧ N =ᵐ[P] D ∘ R := by
  let W (n : ℕ) := Ioc (0 : ℝ) (n : ℝ) ×ˢ (univ : Set M)
  have mw (n) : MeasurableSet (W n) := measurableSet_Ioc.prod MeasurableSet.univ
  let I (n : ℕ) := Classical.choice (timed_poisson_input (restrict_positive_poisson law (n : ℝ)))
  let R (ω : Ω) (n : ℕ) := chainRecord (I n) ω
  let D (z : ℕ → ChainCode) := Measure.sum fun n =>
    (decodeMeasure η (z n)).restrict (disjointed W n)
  have ms (n) : MeasurableSet (disjointed W n) := MeasurableSet.disjointed mw n
  refine ⟨R,D,measurable_pi_iff.mpr (fun n => (chainRecord_exact (I n)).1),?_,?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro B mb
    simp only [D,Measure.sum_apply _ mb,Measure.restrict_apply mb]
    apply Measurable.tsum
    intro n
    exact (Measure.measurable_coe (mb.inter (ms n))).comp
      ((decodeMeasure_measurable η).comp (measurable_pi_apply n))
  let Z := (Ioi (0 : ℝ))ᶜ ×ˢ (univ : Set M)
  have mz : MeasurableSet Z := measurableSet_Ioi.compl.prod MeasurableSet.univ
  have null : ((volume.restrict (Ioi (0 : ℝ))).prod η) Z = 0 := by
    unfold Z
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioi.compl,
      Set.compl_inter_self,measure_empty,zero_mul]
  obtain ⟨mc,ver,distr⟩ := poisson_mass_count law mz (by rw [null]; exact ENNReal.zero_ne_top)
  have zero : ∀ᵐ ω ∂P, massCount N Z ω = 0 := by
    apply (mem_ae_iff_prob_eq_one (mc (measurableSet_singleton 0))).mpr
    rw [← Measure.map_apply mc (measurableSet_singleton 0),distr,null]
    simp [poissonMeasure_singleton]
  have cuts (n : ℕ) : ∀ᵐ ω ∂P, (N ω).restrict (W n) = decodeMeasure η (R ω n) :=
    (recover_poisson_law (restrict_positive_poisson law (n : ℝ)) (I n)).1
  filter_upwards [ae_all_iff.mpr cuts,zero,ver] with ω hc hz hv
  rw [hz,Nat.cast_zero] at hv
  have whole : ∀ᵐ p ∂N ω, p ∈ ⋃ n : ℕ, disjointed W n := by
    rw [iUnion_disjointed]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hv] with p hp
    have hpos : 0 < p.1 := by
      by_contra hn
      exact hp ⟨hn,mem_univ _⟩
    obtain ⟨n,hn⟩ := exists_nat_gt p.1
    exact mem_iUnion.mpr ⟨n,⟨hpos,hn.le⟩,mem_univ _⟩
  refine (Measure.restrict_eq_self_of_ae_mem whole).symm.trans ?_
  rw [Measure.restrict_iUnion (disjoint_disjointed W) ms]
  apply congrArg Measure.sum
  funext n
  change (N ω).restrict (disjointed W n) =
    (decodeMeasure η (R ω n)).restrict (disjointed W n)
  rw [← hc n,Measure.restrict_restrict_of_subset (disjointed_subset W n)]

end SHEUnified

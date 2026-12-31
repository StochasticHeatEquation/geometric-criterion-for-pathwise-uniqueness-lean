import Unified.Theory11.StoppedAtomicDescent14
import Unified.Theory11.NoiseClockV8_14

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified.Stable Unified.Tail
open SHEG14.Selected SHEClosed.Actual.Limit SHEUnified.G20Desc Unified.Theory14.Source
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SHEG14.StoppedSquare
variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {H : ℝ≥0 → Ω → ℝ → E} {M : ℝ≥0 → Ω → E} {G : Set Ω}
    {r T : ℝ≥0} {n : ℕ} {N : Ω → Measure Point}

/-- Stopped witnesses for the supplied actual Hilbert representative when it
is adapted and càdlàg on the original physical observed PRM. -/
theorem observed_stop_data (hn : 0 < n) (g : SHEG14.V8.Observed (rate n) P F N)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : VectorLimit P n N H T M) (ha : Adapted F M)
    (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (hG : MeasurableSet[F r] G) (l : ℝ) (hl : 0 < l) :
    StopData (P.restrict G) (maximum r T M) (clock 2 r T H)
      (stopY H M r T l) (stopZ H M r T l) l := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  have i := (physical_iff_vector hn g.atom_law p hf b).mpr u
  obtain ⟨R,hR,D',_,d,c,f⟩ := external_extension hn g.atom_law
  letI : @IsProbabilityMeasure (Ω × Cloud) (ambient R) (completedLaw R) :=
    SHEUnified.G20Desc.completed_probability (P := R)
  letI : (usual (together F rainHistory) R).IsComplete (completedLaw R) :=
    usual_complete (together F rainHistory) R
  have hr : (usual (together F rainHistory) R).IsRightContinuous := inferInstance
  exact project_stop (U:=Ω × Cloud) (mU:=ambient R) (R:=completedLaw R)
    (F':=usual (together F rainHistory) R) (ρ:=Prod.fst) (D:=D') (hn:=hn) (b:=b)
    d c f p hf i ha hc hG l hl

/-- Literal frozen StoppedL2 for every physical finite-atomic driver and
every past event. Any supplied vector UCP representative is allowed, and
the witnesses arise from an indistinguishable adapted càdlàg representative
of the same original driving measure (not a newly chosen driver). -/
theorem observed_stopped_L2 (hn : 0 < n) (g : SHEG14.V8.Observed (rate n) P F N)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : VectorLimit P n N H T M) (hG : MeasurableSet[F r] G) :
    SHEClosed.Conditional.StoppedL2 (P.restrict G) (maximum r T M) (clock 2 r T H) := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨J,ha,hc,_,v,_,_⟩ := SHEG14.V8.atomic_exists b hn g p hf
  have e := v.unique u
  have he := maximum_ae e r T
  intro l hl
  obtain ⟨hm,hEq,hDoob,hIso⟩ := observed_stop_data hn g p hf v ha hc hG l hl
  refine ⟨stopY H J r T l,stopZ H J r T l,hm,?_,hDoob,hIso⟩
  filter_upwards [hEq,ae_restrict_of_ae he] with ω hw hx h
  exact hx.symm.trans (hw h)

/-- The exact first-moment consequence 18 of the original stopped L2
certificate, tested against any past event. -/
theorem observed_stopped_first (hn : 0 < n) (g : SHEG14.V8.Observed (rate n) P F N)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : VectorLimit P n N H T M) (hG : MeasurableSet[F r] G) :
    (∫⁻ ω in G, maximum r T M ω ∂P) ≤
      18 * ∫⁻ ω in G, (clock 2 r T H ω) ^ (1/2:ℝ) ∂P := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨J,ha,hc,_,v,_,_⟩ := SHEG14.V8.atomic_exists b hn g p hf
  have he := ae_restrict_of_ae (s:=G) (maximum_ae (v.unique u) r T)
  rw [← lintegral_congr_ae he]
  exact SHEClosed.Conditional.stopped_first (P.restrict G) (maximum_meas ha hc r T)
    (p.clock 2 r T) (observed_stopped_L2 hn g p hf v hG)

end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.observed_stop_data
#print axioms SHEG14.StoppedSquare.observed_stopped_L2
#print axioms SHEG14.StoppedSquare.observed_stopped_first

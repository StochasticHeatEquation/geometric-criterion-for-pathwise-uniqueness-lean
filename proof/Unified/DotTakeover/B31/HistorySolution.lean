import Unified.DotTakeover.B31.HistoryReplay

/-! Conditional solutions. The white branch constructs its own driver on
the completed record law. For jumps the missing input is a marked driver
over the conditioned density and compensated observations. No jump
equation, reconstruction or regularity is required of that input. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {X : Paths.Process Ω} {L : Ω → B} {ξ : B → FiniteMeasure ℝ}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_start (h : Gaussian.WeakSolution W γ μ X v)
    (hp : Paths.PathData P F 2 μ X v) :
    Shift.WhiteStart W γ (fun _ => μ) X v := by
  refine ⟨⟨h.admissible,⟨hp.adapted,hp.initial,hp.cadlag,hp.gaussian,
    hp.predictable,hp.leftDensity⟩,?_⟩,hp.fixed⟩
  intro f hf
  obtain ⟨hi,hl,he⟩ := h.equation f hf
  exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩

theorem jump_start (h : Stable.LocalWeakSolution D γ μ X v)
    (hp : Paths.PathData P F α.val μ X v) :
    Shift.JumpStart D γ (fun _ => μ) X v := by
  refine ⟨⟨h.admissible,⟨hp.adapted,hp.initial,hp.cadlag,hp.gaussian,
    hp.predictable,hp.leftDensity⟩,?_⟩,hp.fixed⟩
  intro f hf
  obtain ⟨hi,I,hI,he⟩ := h.equation f hf
  exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩

def WhiteOutput (γ : ℝ) (μ : FiniteMeasure ℝ) (ν : ProbabilityMeasure State) : Prop :=
  ∃ (V : WhiteNoise (sampleLaw ν) (filtration ν)) (Y : Paths.Process (Samples ν)),
    Shift.WhiteStart V γ (fun _ => μ) Y (density ν) ∧
    Identifies (sampleLaw ν) (density ν) Y ∧
    path (density ν) = Prod.fst ∘ sampleState ν ∧
    Limit.white V =ᵐ[sampleLaw ν] Prod.snd ∘ sampleState ν ∧
    (sampleLaw ν).map (whitePair V (density ν)) = (ν : Measure State)

theorem white_output {ν : ProbabilityMeasure State} (ha : Admissible 2 γ)
    (hc : WhiteRealization ν) (hr : Replay 2 γ μ (ν : Measure State)) :
    WhiteOutput γ μ ν := by
  obtain ⟨raw,V,hV,he⟩ := hc
  have hp : Paths.PredictableField (filtration ν).predictable (density ν) := raw.predictable
  have hl : LocalField (sampleLaw ν) (density ν) := raw.localField
  obtain ⟨hw,_⟩ := realized_white V .power ha.power ha.sub hp hl
  have ht := white_trace ha hp hl hw
  have hz : Measurable (whitePair V (density ν)) := white_pair_meas V hp hl
  have h := replay ha hr hz he ht
  obtain ⟨Y,hy,hd,hu,_⟩ := white ha.power ha.sub hp (limit_rep hp hl) hw h
  exact ⟨V,Y,white_start hy hd,hu,raw.exactPath,hV,he⟩

/-- Every initial history except for a single null set. In particular the
history variable may be the identity into a coarser measurable space. -/
theorem initial_white [Nonempty State] (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.WhiteEvolution W γ (ξ ∘ L) X v) :
    ∀ᵐ b ∂P.map L, WhiteOutput γ (ξ b) (fibreLaw (whitePair W v) L P b) := by
  have hp := h.paths.predictable
  have hl := white_local h
  have ha : Admissible 2 γ := ⟨by norm_num,le_rfl,h.admissible.1,h.admissible.2⟩
  obtain ⟨hw,_⟩ := realized_white W .power ha.power ha.sub hp hl
  have hz : Measurable (whitePair W v) := white_pair_meas W hp hl
  have hr := conditional_replay ha (hL.mono (F.le _) le_rfl) hξ hz
    (white_trace ha hp hl hw) (white_original h hw)
  filter_upwards [hr,conditional_white W hL hp hl] with b he hc
  exact white_output ha hc he

theorem initial_jump_replay [Nonempty State] (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.JumpEvolution D γ (ξ ∘ L) X v) :
    ∀ᵐ b ∂P.map L, Replay α.val γ (ξ b) (condDistrib (jumpPair D v) L P b) := by
  have hp := h.paths.predictable
  have hl := jump_local h
  have ha : Admissible α.val γ :=
    ⟨α.property.1,α.property.2.le,h.admissible.1,h.admissible.2⟩
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D .power ha.power ha.sub hp hl
  have hi' : Integrals D γ v (fun t g => I g t) := hi
  have hz : Measurable (jumpPair D v) := stable_pair_meas D hp hl
  exact conditional_replay ha (hL.mono (F.le _) le_rfl) hξ hz
    (jump_trace ha hp hl hi') (jump_original h hi')

/-- Replay needs the *joint* law of the observed density and driver.
The field is constructed by the predictable display of the density
record. The law of the marked input alone would not suffice. -/
theorem jump_output {ν : Measure State} {Z : Ω → Space} (ha : Admissible α.val γ)
    (hr : Replay α.val γ μ ν) (hz : Measurable Z) (hp : ∀ t, seen Z t ≤ F t)
    (he : P.map (fun ω => (Z ω,Limit.stable D ω)) = ν) :
    ∃ Y : Paths.Process Ω, Shift.JumpStart D γ (fun _ => μ) Y (display Z) ∧
      Identifies P (display Z) Y ∧ path (display Z) = Z ∧
      P.map (jumpPair D (display Z)) = ν := by
  have hf : pastFilter hz ≤ F := hp
  have hv := display_pred hf
  have hl := display_local (P:=P) hf
  have hx := path_display hf
  have hm : Measurable (jumpPair D (display Z)) := stable_pair_meas D hv hl
  have hν : P.map (jumpPair D (display Z)) = ν := by
    unfold jumpPair
    rw [hx]
    exact he
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D .power ha.power ha.sub hv hl
  have hi' : Integrals D γ (display Z) (fun t g => I g t) := hi
  have h := replay ha hr hm hν (jump_trace ha hv hl hi')
  obtain ⟨Y,hy,hd,hu,_⟩ := jump ha.power ha.sub hv (limit_rep hv hl) hi' h
  exact ⟨Y,jump_start hy hd,hu,hx,hν⟩

end SHEUnified.Group11.Fibre

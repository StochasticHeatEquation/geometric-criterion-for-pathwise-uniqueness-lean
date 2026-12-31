import STV8Restart

/-! Positive detection at a deterministic cut. The paths in the
hypotheses are the centered post-cut paths. The killed mass is read
at its original time. No behavior of this mass after 2 is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L : Measure E}
    {f : Reader E} {α γ c C H q : ℝ}

omit [IsProbabilityMeasure P] in
theorem JointOnStart.congr {Z Z' : Ω → Pair} {A : Set Ω} {X Y : Ω → State}
    (h : JointOnStart P F Z A L f X Y) (he : Z' =ᵐ[P.restrict A] Z) :
    JointOnStart P F Z' A L f X Y := by
  intro B hB sub
  exact (Measure.map_congr (ae_restrict_of_ae_restrict_of_subset sub he)).trans (h B hB sub)

def centeredCut (x : ℝ) (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0)
    (θ : Ω → Ω) : Paths.Process Ω :=
  fun v w => (A.indicator (fun w => X (t+v) (θ w)) w).map (fun y => y-x)

omit m in
theorem centeredCut_mass (x : ℝ) (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0)
    (θ : Ω → Ω) (v : ℝ≥0) (w : Ω) :
    ((centeredCut x A X t θ v w).mass : ℝ) =
      (A.indicator (fun w => X (t+v) (θ w)) w).toMeasure.real univ := by
  simp only [centeredCut,← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass,
    FiniteMeasure.toMeasure_map,measureReal_def]
  have h : Measurable (fun y : ℝ => y - x) := measurable_id.sub measurable_const
  rw [Measure.map_apply h MeasurableSet.univ,preimage_univ]

abbrev post (F : Filtration ℝ≥0 m) (t : ℝ≥0) :=
  Shift.filtration (τ:=fun _ => t) (isStoppingTime_const F t)

/-- The restricted product version of the bounds on the physical clock.
The constants precede the choice of cut, the two paths and their starts. -/
def ElapsedBounds (D : Branch E) (α γ c C H q : ℝ) : Prop :=
  ∃ c₁ C₁ c₂ C₂ K₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∃ η : ℝ, 0 < η ∧ ∀ J : ℕ, 1 ≤ J → s J ≤ η →
      ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 < r ∧
      ∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → ξ ≤ ξ₀ → (α < 2 → Icc (-r) r ⊆ U) →
      ∀ (L : Measure E) (f : Reader E), D ξ U L f →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (t : ℝ≥0), t ≤ 2 → ((2-t : ℝ≥0) : ℝ) ∈ Icc (1/2:ℝ) (3/4) →
      ∀ (N : ClockRoot.Driver P (post F t) α) (X Y : Paths.Process Ω) (p₁ p₂ : Paths.Field Ω)
        (C₀ : Set Ω) (ν₀ : Ω → State) (d : Ω → ℝ) (π₀ : Ω → Measure ℝ),
      DrivenPair N U ξ γ X Y p₁ p₂ →
      Starts P (post F t) X Y C₀ ν₀ d π₀ J c C (scaling α γ) →
      (∀ B, MeasurableSet[F t] B → B ⊆ C₀ →
        (P.restrict B).map (record X Y) =
          (((P.restrict B).map (fun w => (X 0 w,Y 0 w))).prod L).map (readBoth f)) →
      ∀ {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q →
      ∀ (B : ℝ≥0 → Ω → ℝ),
      KilledTo P (post F t) X Y (fun v => B (v+t)) (2-t) →
      BrownianMean P (post F t) X Y C₀ (fun v => B (v+t)) W Q J (2-t) K q →
      let I := {w | ∀ v ≤ 2-t, c₁ * (s J + (v:ℝ))^H ≤ B (v+t) w ∧ gap X Y v w ≤ C₁}
      MeasurableSet[F 2] I ∧ ∀ᵐ w ∂P,
        c₂ * gap X Y 0 w ≤ P[I.indicator (fun _ => (1:ℝ)) | F t] w ∧
        P[I.indicator (fun _ => (1:ℝ)) | F t] w ≤ C₂ * gap X Y 0 w ∧
        (w ∉ C₀ → P[I.indicator (fun _ => (1:ℝ)) | F t] w = 0)

theorem ConditionalBounds.elapsed {D : Branch E}
    (h : ConditionalBounds.{v,w} D α γ c C H q) (hr : Realizes D α γ)
    (hc : 0 < c) : ElapsedBounds.{v,w} D α γ c C H q := by
  obtain ⟨c₁,C₁,c₂,C₂,K₀,h₁,h₁',h₂,h₂',hK₀,h⟩ := h
  refine ⟨c₁,C₁,c₂,C₂,K₀,h₁,h₁',h₂,h₂',hK₀,?_⟩
  intro K hK
  obtain ⟨η,hη,e⟩ := h K hK
  refine ⟨η,hη,?_⟩
  intro J hJ hsmall
  obtain ⟨ξ₀,r,hξ₀,hr₀,run⟩ := e J hJ hsmall
  refine ⟨ξ₀,r,hξ₀,hr₀,?_⟩
  intro ξ U hp hx hU L f hD Ω m P iP F iF rF t ht hu N X Y p₁ p₂ C₀ ν₀ d π₀ hpair hs
    hl Ξ mΞ Q iQ W hW B hB hmean
  obtain ⟨hf,_,S,_,M,_,_,hM,_⟩ := hr ξ U L f hD
  have _ : IsProbabilityMeasure L := ⟨by
    rw [← hM.map_eq,Measure.map_apply hM.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have h0 : post F t 0 = F t := (Shift.const F t 0).trans (by rw [add_zero])
  have h2 : post F t (2-t) = F 2 :=
    (Shift.const F t (2-t)).trans (by rw [add_tsub_cancel_of_le ht])
  have law := pairLaw_of_joint hpair.record_meas hs.startEvent hf (hpair.upper.adapted 0)
    (hpair.lower.adapted 0) (by
      intro A ma sub
      rw [h0] at ma
      exact hl A ma sub)
  obtain ⟨me,hb⟩ := run ξ U hp hx hU L f hD N X Y p₁ p₂ C₀ ν₀ d π₀ hpair hs law W hW
    (fun v => B (v+t)) (2-t) hu.1 hu.2 hB hmean
  rw [h2] at me
  rw [h0] at hb
  refine ⟨me,?_⟩
  filter_upwards [hb,hs.mass hc] with w hw hm
  rw [hm]
  exact hw

end DS5.Success.V8

#check @DS5.Success.V8.ConditionalBounds.elapsed
#print axioms DS5.Success.V8.ConditionalBounds.elapsed
#print axioms DS5.Success.V8.centeredCut_mass

import STV8Local

/-! V8 success-transfer-proof. The ordered-growth proposition is an
explicit conditional argument. No assumption on a conditional law of
the killed path, no extra moment of the lower start, and no assumption
on the sign of H are used. -/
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

variable {E : Type} [MeasurableSpace E] {α γ ρ c C q H : ℝ}

/-- Directly usable mass hypotheses. Only the observed interval matters. -/
structure KilledTo {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω) (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Prop where
  super : SuperTo P F B u
  right : RC P B u
  nonneg : ∀ t ≤ u, 0 ≤ᵐ[P] B t
  dominated : ∀ t ≤ u, B t ≤ᵐ[P] gap X Y t

def killedMass {Ω : Type*} (Z : Paths.Process Ω) (t : ℝ≥0) (w : Ω) : ℝ := (Z t w).mass

/-- Domination by the unrestricted difference as measures suffices. -/
theorem KilledTo.of_measure {Ω : Type v} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {X Y Z : Paths.Process Ω} {u : ℝ≥0}
    (h : SuperTo P F (killedMass Z) u) (hr : RC P (killedMass Z) u)
    (ho : ∀ᵐ w ∂P, ∀ t ≤ u, (Y t w).toMeasure ≤ (X t w).toMeasure)
    (hd : ∀ t ≤ u, ∀ᵐ w ∂P, (Z t w).toMeasure ≤ (X t w).toMeasure - (Y t w).toMeasure) :
    KilledTo P F X Y (killedMass Z) u := by
  refine ⟨h,hr,fun t _ => ae_of_all _ (fun w => (Z t w).mass.coe_nonneg),?_⟩
  intro t ht
  filter_upwards [ho,hd t ht] with w hw hz
  have hl := hz univ
  rw [Measure.sub_apply MeasurableSet.univ (hw t ht)] at hl
  have he := ENNReal.toReal_mono
    (ne_top_of_le_ne_top (measure_ne_top (X t w).toMeasure univ) tsub_le_self) hl
  rw [ENNReal.toReal_sub_of_le (hw t ht univ) (measure_ne_top _ _)] at he
  exact he

/-- Uniform conditional probabilities. The Brownian space and the actual
pair space can be different. The thresholds precede both, the starts,
the common reader, the coefficient and the observation time. -/
def ConditionalBounds (D : Branch E) (α γ c C H q : ℝ) : Prop :=
  ∃ c₁ C₁ c₂ C₂ K₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 1 ≤ K₀ ∧
    ∀ K ≥ K₀, ∃ η : ℝ, 0 < η ∧ ∀ J : ℕ, 1 ≤ J → s J ≤ η →
      ∃ ξ₀ r : ℝ, 0 < ξ₀ ∧ 0 < r ∧
      ∀ (ξ : ℝ) (U : Set ℝ), 0 < ξ → ξ ≤ ξ₀ → (α < 2 → Icc (-r) r ⊆ U) →
      ∀ (L : Measure E) (f : Reader E), D ξ U L f →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (N : ClockRoot.Driver P F α) (X Y : Paths.Process Ω) (p₁ p₂ : Paths.Field Ω)
        (C₀ : Set Ω) (ν₀ : Ω → State) (d : Ω → ℝ) (π₀ : Ω → Measure ℝ),
      DrivenPair N U ξ γ X Y p₁ p₂ →
      Starts P F X Y C₀ ν₀ d π₀ J c C (scaling α γ) →
      PairLaw P F (record X Y) C₀ L f (X 0) (Y 0) →
      ∀ {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
        (W : ℝ≥0 → Ξ → ℝ), IsBrownianReal W Q →
      ∀ (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0), (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      KilledTo P F X Y B u → BrownianMean P F X Y C₀ B W Q J u K q →
      let I := {w | ∀ t ≤ u, c₁ * (s J + (t:ℝ))^H ≤ B t w ∧ gap X Y t w ≤ C₁}
      MeasurableSet[F u] I ∧ ∀ᵐ w ∂P,
        c₂ * d w ≤ P[I.indicator (fun _ => (1:ℝ)) | F 0] w ∧
        P[I.indicator (fun _ => (1:ℝ)) | F 0] w ≤ C₂ * d w ∧
        (w ∉ C₀ → P[I.indicator (fun _ => (1:ℝ)) | F 0] w = 0)

/-- Assembly using exactly the conditional joint law of the full pair.
The loss of one eighth is uniform over all admissible starting laws. -/
theorem from_growth {D : Branch E} (hr : Realizes D α γ) (ha : RootAux.Admissible α γ)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling α γ + 1/2 < H)
    (hg : Growth D (c/2) C (scaling α γ) H) : ConditionalBounds.{v,w} D α γ c C H q := by
  obtain ⟨R,η,hR,hη,g⟩ := hg
  have ht := terminal_pos H hR
  have hH' : 0 ≤ H := by linarith [exponent_pos ha]
  obtain ⟨K₀,hK₀,loss⟩ := Group01Cross.brownian_killing_loss_uniform.{w}
    hq (hc.le.trans hC) (by norm_num : (0:ℝ) < 1/8)
  refine ⟨R⁻¹/2,R,R⁻¹/2,(terminalFloor H R)⁻¹,K₀,by positivity,hR,
    by positivity,inv_pos.mpr ht,hK₀,?_⟩
  intro K hK
  refine ⟨min η (1/4),lt_min hη (by norm_num),?_⟩
  intro J _ hJ
  obtain ⟨hη',hj⟩ := le_min_iff.mp hJ
  obtain ⟨ξ₀,r,hξ₀,hr₀,run⟩ := g J hη'
  refine ⟨ξ₀,r,hξ₀,hr₀,?_⟩
  intro ξ U hp hξ cover L f hd Ω m P iP F iF rF N X Y p₁ p₂ C₀ ν₀ d π₀ h hs hl
    Ξ mΞ Q iQ W hW B u hu hu' hB hmean
  have hU : Icc (-r) r ⊆ U := by
    rcases ha.upper.eq_or_lt with he|hsmall
    · obtain ⟨_,b,_,_,_,_,hu',_⟩ := hr ξ U L f hd
      rw [← hu',b.full he]
      exact subset_univ _
    · exact cover hsmall
  have hu2 : u ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith
  have full := full_weight h hs hc hC hl (run ξ U hp hξ hU L f hd)
  have loss₈ := killed_eighth h.martingale hB.super hu2 (hB.nonneg u le_rfl)
    hs hc hC hmean hW (fun π iπ hi hm =>
      loss K hK J u u.coe_nonneg (by linarith) (brownian_lift hW π)
        (measurePreserving_fst (μ:=π) (ν:=Q)).hasLaw hi hm)
  have success := stopped_transfer h.martingale hB.super hu hu' hj
    (h.right _) hB.right (h.nonneg le_rfl) (hB.nonneg u le_rfl)
    (hB.dominated u le_rfl) hH' hR full loss₈
  have he : (fun t : ℝ≥0 => R⁻¹/2 * (s J + (t:ℝ))^H) =
      fun t => floorAt J H R t / 2 := by
    funext t
    unfold floorAt
    ring
  rw [← he] at success
  refine ⟨success.1,?_⟩
  filter_upwards [success.2,hs.mass hc,hs.outside] with w hw hm ho
  rw [hm] at hw
  have lo := (show R⁻¹/2 * d w = d w / 2 / R by ring).trans_le hw.1
  have up := hw.2.trans_eq (show d w / terminalFloor H R =
    (terminalFloor H R)⁻¹ * d w by ring)
  refine ⟨lo,up,fun hw' => ?_⟩
  rw [(ho hw').1,mul_zero] at lo up
  exact le_antisymm up lo

theorem success_transfer {D : Branch E} (hr : Realizes D α γ)
    (ha : RootAux.Admissible α γ) (hρ : ReturnExponent.{z} α γ ρ)
    (hstrict : scaling α γ + ρ < 1) (hc : 0 < c) (hC : c ≤ C)
    (hq : 2 < q) (hH : scaling α γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} α γ ρ) :
    ConditionalBounds.{v,w} D α γ c C H q :=
  from_growth hr ha hc hC hq hH (of_ordered_growth hr ha hρ hstrict hc hC hH growth)

theorem success_white (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} 2 γ ρ) (hstrict : scaling 2 γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling 2 γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} 2 γ ρ) :
    ConditionalBounds.{v,w} (whiteMaps γ) 2 γ c C H q := by
  have ha : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  exact success_transfer (white_realizes ha) ha hρ hstrict hc hC hq hH growth

theorem success_marked (a : Stable.Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hρ : ReturnExponent.{z} a.val γ ρ) (hstrict : scaling a.val γ + ρ < 1)
    (hc : 0 < c) (hC : c ≤ C) (hq : 2 < q) (hH : scaling a.val γ + 1/2 < H)
    (growth : OrderedGrowth.{0,z} a.val γ ρ) :
    ConditionalBounds.{v,w} (markMaps a γ) a.val γ c C H q := by
  have ha : RootAux.Admissible a.val γ := ⟨a.property.1,a.property.2.le,hg,hg'⟩
  exact success_transfer (marked_realizes a ha) ha hρ hstrict hc hC hq hH growth

end DS5.Success.V8

#check @DS5.Success.V8.success_white
#print axioms DS5.Success.V8.success_white
#check @DS5.Success.V8.success_marked
#print axioms DS5.Success.V8.success_marked

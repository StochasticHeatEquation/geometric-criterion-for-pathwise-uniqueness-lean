import STV8Paths
import STV8Readers

/-! The unrestricted event is read under the stipulated joint law.
The killed path is used only via its own supermartingale property,
domination, and the prescribed Brownian survival mean. -/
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

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {C₀ : Set Ω} {ν₀ : Ω → State} {d : Ω → ℝ}
    {π₀ : Ω → Measure ℝ} {J : ℕ} {c C k α γ ξ H R K q : ℝ} {U : Set ℝ}
    {D : ClockRoot.Driver P F α} {p₁ p₂ : Paths.Field Ω}
    {E : Type} [MeasurableSpace E] {L : Measure E} {f : Reader E}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {B : ℝ≥0 → Ω → ℝ} {u : ℝ≥0}

/-- The previous canonical tube bound is transported only on C₀. -/
theorem full_weight (h : DrivenPair D U ξ γ X Y p₁ p₂)
    (hs : Starts P F X Y C₀ ν₀ d π₀ J c C k) (hc : 0 < c) (hC : c ≤ C)
    (hl : PairLaw P F (record X Y) C₀ L f (X 0) (Y 0))
    (hg : ∀ (x y : State) (b : ℝ) (π : Measure ℝ),
      admissibleStart (c/2) C k J x y b π → BiasedTube L f x y b J H R) :
    let M := gap X Y
    ∀ᵐ w ∂P, 3 * M 0 w / 4 ≤
      P[(tube M M (floorAt J H R) R (last J)).indicator (M 2) | F 0] w := by
  let Z := record X Y
  have h2 : process Z 2 =ᵐ[P] gap X Y 2 := h.agrees.mono fun _ hw => hw 2
  have h0 : process Z 0 =ᵐ[P] gap X Y 0 := h.agrees.mono fun _ hw => hw 0
  have hi := (h.martingale.integrable 2 le_rfl).congr h2.symm
  have hn := (h.nonneg (t:=2) le_rfl).trans h2.symm.le
  have hz : ∀ᵐ w ∂P, w ∉ C₀ → process Z 0 w = 0 := by
    filter_upwards [h0,hs.mass hc,hs.outside] with w hw hm ho hA
    exact hw.trans (hm.trans (ho hA).1)
  have ho : ∀ᵐ w ∂P, w ∈ C₀ → 0 < process Z 0 w ∧
      BiasedTube L f (X 0 w) (Y 0 w) (process Z 0 w) J H R := by
    filter_upwards [h0,hs.bounds hc hC] with w hw hstart hA
    obtain ⟨pos,prob,eq,low,hi⟩ := hstart hA
    rw [hw]
    exact ⟨pos,hg _ _ _ (π₀ w) ⟨pos,prob,eq,(mul_le_mul_of_nonneg_right
      (half_le_self hc.le) (Real.rpow_nonneg (s_pos J).le _)).trans low,hi⟩⟩
  have g := pair_growth h.record_meas hi hn hz hl ho
  have he :
      (tube (process Z) (process Z) (floorAt J H R) R (last J)).indicator (process Z 2) =ᵐ[P]
      (tube (gap X Y) (gap X Y) (floorAt J H R) R (last J)).indicator (gap X Y 2) := by
    filter_upwards [h.agrees] with w hw
    have em : w ∈ tube (process Z) (process Z) (floorAt J H R) R (last J) ↔
        w ∈ tube (gap X Y) (gap X Y) (floorAt J H R) R (last J) := by
      simp only [tube,mem_ofPred_eq,Z,hw]
    by_cases hmem : w ∈ tube (gap X Y) (gap X Y) (floorAt J H R) R (last J)
    · rw [indicator_of_mem hmem,indicator_of_mem (em.mpr hmem)]
      exact hw 2
    · rw [indicator_of_notMem hmem,indicator_of_notMem (mt em.mp hmem)]
  dsimp only
  filter_upwards [h0,g,condExp_congr_ae (m:=F 0) he] with w he0 hw he'
  rw [← he',← he0]
  exact hw

/-- Only a bound on the nonnegative integral was required in Starts.
The mean below is against the actual difference measure at time zero. -/
def BrownianMean (P : Measure Ω) (F : Filtration ℝ≥0 m) (X Y : Paths.Process Ω)
    (C₀ : Set Ω) (B : ℝ≥0 → Ω → ℝ) (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ)
    (J : ℕ) (u : ℝ≥0) (K q : ℝ) : Prop :=
  ∀ᵐ w ∂P, w ∈ C₀ →
    P[B u | F 0] w = ∫ x, survival W Q J u K q x ∂initialGap X Y w

omit [F.IsRightContinuous] [IsProbabilityMeasure P] [F.IsComplete P] in
theorem killed_eighth (hM : MartingaleTo P F (gap X Y) 2) (hB : SuperTo P F B u)
    (hu : u ≤ 2) (hn : 0 ≤ᵐ[P] B u)
    (hs : Starts P F X Y C₀ ν₀ d π₀ J c C k) (hc : 0 < c) (hC : c ≤ C)
    (hm : BrownianMean P F X Y C₀ B W Q J u K q) (hW : IsBrownianReal W Q)
    (hloss : ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
      Integrable (fun x => x^4) π → (∫ x, x^4 ∂π) ≤ C*s J^2 →
      (π.prod Q).real (failure Prod.fst (liftW W) J u K q) < 1/8) :
    ∀ᵐ w ∂P, P[gap X Y u - B u | F 0] w ≤ gap X Y 0 w / 8 := by
  filter_upwards [hs.bounds hc hC,hs.outside,hs.difference,hs.mass hc,hm,
    condExp_sub (hM.integrable u hu) (hB.integrable u le_rfl) (F 0),
    hM.conditional 0 u bot_le hu,condExp_nonneg (m:=F 0) hn]
    with w hw ho hd he hmean hsub hmart hp
  rw [hsub,Pi.sub_apply,hmart]
  by_cases ha : w ∈ C₀
  · obtain ⟨pos,hπ,_,_,_,hi,h4,_⟩ := hw ha
    have ht := hloss _ hi h4
    rw [hmean ha,hd ha,integral_smul_measure,smul_eq_mul,← he,ENNReal.toReal_ofReal pos.le,
      (survival_mean hW (π₀ w) J u K q).2]
    nlinarith only [mul_le_mul_of_nonneg_left ht.le pos.le]
  · rw [he,(ho ha).1,zero_div]
    exact sub_le_self 0 hp

omit [F.IsRightContinuous] in
theorem stopped_transfer {M : ℝ≥0 → Ω → ℝ}
    (hM : MartingaleTo P F M 2) (hB : SuperTo P F B u)
    (hu : (1:ℝ)/2 ≤ u) (hu' : (u:ℝ) ≤ 3/4) (hJ : s J ≤ 1/4)
    (hm : RC P M (last J)) (hb : RC P B u) (nn : 0 ≤ᵐ[P] M 2)
    (ny : 0 ≤ᵐ[P] B u) (dom : B u ≤ᵐ[P] M u)
    (hH : 0 ≤ H) (hR : 0 < R)
    (hg : ∀ᵐ w ∂P, 3 * M 0 w / 4 ≤
      P[(tube M M (floorAt J H R) R (last J)).indicator (M 2) | F 0] w)
    (hl : ∀ᵐ w ∂P, P[M u - B u | F 0] w ≤ M 0 w / 8) :
    let S := tube B M (fun v => floorAt J H R v / 2) R u
    MeasurableSet[F u] S ∧ ∀ᵐ w ∂P,
      M 0 w / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F 0] w ∧
      P[S.indicator (fun _ => (1:ℝ)) | F 0] w ≤ M 0 w / terminalFloor H R := by
  have hx : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (by linarith)
  have hur : u ≤ last J := NNReal.coe_le_coe.mp (by linarith)
  have hr : last J ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith [s_pos J]
  have hδ : terminalFloor H R ≤ floorAt J H R u / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2)
        (show (1:ℝ)/2 ≤ s J + (u:ℝ) by linarith [s_pos J]) hH) (inv_nonneg.mpr hR.le))
          (by norm_num : (0:ℝ) ≤ 2)
  have et := stop_tube (B:=M) (M:=M) hr hr (floorAt J H R) R
  have es := stop_tube (B:=B) (M:=M) (le_refl u) (hur.trans hr)
    (fun t => floorAt J H R t / 2) R
  have em := stop_value M (hur.trans hr)
  have eb := stop_value B (le_refl u)
  have e2 := stop_value M (le_refl (2:ℝ≥0))
  have e0 := stop_value M (show (0:ℝ≥0) ≤ 2 from bot_le)
  have h := transfer hM.stopped hB.stopped hur hr (stop_rc hr hm) (stop_rc le_rfl hb)
    (by rwa [e2]) (by rw [em]; exact ny.trans dom) (by rwa [eb,em])
    (floor_cont J H R) hR (terminal_pos H hR) hδ (by rwa [et,e2,e0]) (by rwa [em,eb,e0])
  simpa only [es,e0] using h

end DS5.Success.V8

import DS5PairGrowth
import DS5SuccessClock

/-! Uniform K and all event constants precede every start, law and driver.
    The remaining deterministic tube input has exactly the terminal mass bias. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong
open scoped NNReal ENNReal
namespace DS5.Success
set_option maxHeartbeats 640000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe v w
variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ξ → ℝ} {q C H R : ℝ}

theorem unrestricted_all (hW : IsBrownianReal W Q) (hq : 2 < q) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, s J ≤ 1/4 →
      ∀ u : ℝ≥0, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P], ∀ (A : Set Ω) (law : Ω → Measure ℝ) (M Y : ℝ≥0 → Ω → ℝ),
      Martingale M F P → Supermartingale Y F P →
      RC P M (last J) → RC P Y u → 0 ≤ᵐ[P] M 2 → 0 ≤ᵐ[P] Y u → Y u ≤ᵐ[P] M u →
      Start P F M Y A law W Q J u K q C →
      (∀ᵐ ω ∂P, 3 * M 0 ω / 4 ≤
        P[(tube M M (floorAt J H R) R (last J)).indicator (M 2) | F 0] ω) →
      let S := tube Y M (fun v => floorAt J H R v / 2) R u
      MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
        M 0 ω / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ∧
        P[S.indicator (fun _ => (1:ℝ)) | F 0] ω ≤ M 0 ω / terminalFloor H R := by
  obtain ⟨K₀,h1,h0⟩ := uniform_threshold hq hc (by norm_num : (0:ℝ) < 1/8)
  refine ⟨K₀,h1,?_⟩
  intro K hK J hJ u hu hl Ω m P iP F iF A law M Y hM hY rm ry nn ny dom hs growth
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
  exact transfer hM hY hur hr rm ry nn (ny.trans dom) dom (floor_cont J H R)
    hR (terminal_pos H hR) hδ growth
    (eighth hW hq (by linarith : 0 < K) (h0 K hK J).le hM hY ny hs)


theorem finite_all (hW : IsBrownianReal W Q) (hq : 2 < q) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, s J ≤ 1/4 →
      ∀ u : Clock, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration Clock m} [F.IsComplete P], ∀ (A : Set Ω) (law : Ω → Measure ℝ) (M Y : Clock → Ω → ℝ),
      Martingale M F P → Supermartingale Y F P →
      clockRC P M → clockRC P Y → 0 ≤ᵐ[P] M endTime → 0 ≤ᵐ[P] Y u → Y u ≤ᵐ[P] M u →
      StartMean P F M Y A law W Q J u K q C →
      (∀ᵐ ω ∂P, 3 * M startTime ω / 4 ≤
        P[(clockTube M M (fun t => R⁻¹ * (s J + t)^H) R (1 - s J)).indicator
          (M endTime) | F startTime] ω) →
      let S := clockTube Y M (fun t => R⁻¹ * (s J + t)^H / 2) R u
      MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
        M startTime ω / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ∧
        P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ≤
          M startTime ω / terminalFloor H R := by
  obtain ⟨K₀,hK₀,ok⟩ := unrestricted_all.{v,w} hW hq hc hH hR
  refine ⟨K₀,hK₀,?_⟩
  intro K hK J hJ u hu hu' Ω m P iP F iF A law M Y hM hY rm ry nm ny dom hs growth
  letI : (held F).IsComplete P := held_complete
  have zero : held F 0 = F startTime := congrArg F cap_zero
  have atU : held F (asNN u) = F u := congrArg F (cap_at u)
  have hl : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (by linarith)
  have h1 := held_tube M M (fun t => R⁻¹ * (s J + t)^H) R
    (show ((last J):ℝ) ≤ 2 by linarith [s_pos J])
  change tube (M ∘ capped) (M ∘ capped) (floorAt J H R) R (last J) = _ at h1
  rw [hl] at h1
  have h2 := held_tube Y M (fun t => R⁻¹ * (s J + t)^H / 2) R
    (show ((asNN u):ℝ) ≤ 2 from u.property.2)
  change tube (Y ∘ capped) (M ∘ capped) (fun v => floorAt J H R v / 2) R (asNN u) = _ at h2
  have ht := ok K hK J hJ (asNN u) hu hu' A law (M ∘ capped) (Y ∘ capped)
    (held_mart hM) (held_super hY) (held_rc rm _) (held_rc ry _)
    (by simpa only [Function.comp_apply,cap_two] using nm)
    (by simpa only [Function.comp_apply,cap_at] using ny)
    (by simpa only [Function.comp_apply,cap_at] using dom)
    (by simpa only [Start,StartMean,Function.comp_apply,cap_zero,cap_at,zero,coe_asNN] using hs)
    (by simpa only [Function.comp_apply,cap_zero,cap_two,zero,h1] using growth)
  rw [atU] at ht
  simpa only [h2,Function.comp_apply,cap_zero,zero,coe_asNN] using ht



variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def massPair (Z : Ω → Pair) (t : Clock) := process Z (asNN t)

theorem massPair_rc (Z : Ω → Pair) : clockRC P (massPair Z) := by
  have h : Continuous asNN := by
    have he : asNN = fun t : Clock => Real.toNNReal (t:ℝ) := by
      funext t
      exact NNReal.eq (Real.coe_toNNReal _ t.property.1).symm
    rw [he]
    exact continuous_real_toNNReal.comp continuous_subtype_val
  filter_upwards with ω
  intro t
  exact (diff_rc (Z ω) (asNN t)).comp h.continuousWithinAt
    (fun _ he => NNReal.coe_le_coe.mp he)

theorem event_clocks (Z : Ω → Pair) (J : ℕ) (hJ : s J ≤ 1/4) (H R : ℝ) :
    tube (process Z) (process Z) (floorAt J H R) R (last J) =
      clockTube (massPair Z) (massPair Z) (fun t => R⁻¹ * (s J + t)^H) R (1-s J) := by
  have hx : ((last J):ℝ) = 1 - s J := Real.coe_toNNReal _ (by linarith)
  ext ω
  constructor
  · intro he t ht
    exact he (asNN t) (NNReal.coe_le_coe.mp ((coe_asNN t).trans_le (ht.trans_eq hx.symm)))
  · intro he t ht
    have hb := (NNReal.coe_le_coe.mpr ht).trans_eq hx
    have hc : (t:ℝ) ≤ 2 := by linarith [s_pos J]
    exact he ⟨t,t.coe_nonneg,hc⟩ hb

theorem success_transfer (hW : IsBrownianReal W Q) (hq : 2 < q) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, s J ≤ 1/4 →
      ∀ u : Clock, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration Clock m} [F.IsComplete P], ∀ {E : Type} [MeasurableSpace E]
        (ρ : Measure E) (f : Reader E) (X Y : Ω → State)
        (A : Set Ω) (law : Ω → Measure ℝ) (Z : Ω → Pair) (B : Clock → Ω → ℝ),
      let M := massPair Z
      Measurable Z → Martingale M F P → Supermartingale B F P →
      clockRC P B → 0 ≤ᵐ[P] M endTime → 0 ≤ᵐ[P] B u → B u ≤ᵐ[P] M u →
      StartMean P F M B A law W Q J u K q C →
      PairLaw P (held F) Z A ρ f X Y →
      (∀ᵐ ω ∂P, ω ∈ A → 0 < M startTime ω ∧
        BiasedTube ρ f (X ω) (Y ω) (M startTime ω) J H R) →
      let S := clockTube B M (fun t => R⁻¹ * (s J + t)^H / 2) R u
      MeasurableSet[F u] S ∧ ∀ᵐ ω ∂P,
        M startTime ω / 2 / R ≤ P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ∧
        P[S.indicator (fun _ => (1:ℝ)) | F startTime] ω ≤
          M startTime ω / terminalFloor H R := by
  obtain ⟨K₀,hK₀,h⟩ := finite_all.{v,w} hW hq hc hH hR
  refine ⟨K₀,hK₀,?_⟩
  intro K hK J hJ u hu hu' Ω m P iP F iF E mE ρ f X Y A law Z B M mz hM hB rc nm nb dom hs hl ho
  apply h K hK J hJ u hu hu' A law M B hM hB (massPair_rc Z) rc nm nb dom hs
  have gg := pair_growth mz (hM.integrable endTime) nm (hs.mono fun _ hw => hw.1) hl ho
  rw [event_clocks Z J hJ H R] at gg
  have h0 : held F 0 = F startTime := congrArg F cap_zero
  rw [h0] at gg
  exact gg

#print axioms unrestricted_all
#print axioms finite_all
#print axioms event_clocks
#print axioms success_transfer
end DS5.Success

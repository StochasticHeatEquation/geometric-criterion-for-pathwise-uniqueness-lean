import DS5Success

/-! Finite time horizon of success-transfer. Extend processes and their
    filtration deterministically after time two, then remove the extension
    from every event and conditional expectation in the conclusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Unified.Theory07.Killing
namespace DS5.Success
set_option maxHeartbeats 1600000

def capped (t : ℝ≥0) : Clock :=
  ⟨min (t:ℝ) 2,le_min t.coe_nonneg (by norm_num),min_le_right _ _⟩
def asNN (u : Clock) : ℝ≥0 := ⟨u.val,u.property.1⟩
theorem coe_asNN (u : Clock) : ((asNN u):ℝ) = (u:ℝ) := rfl
def endTime : Clock := ⟨2,by norm_num,le_rfl⟩

theorem cap_zero : capped 0 = startTime := by
  apply Subtype.ext
  norm_num [capped,startTime]
theorem cap_two : capped 2 = endTime := by
  apply Subtype.ext
  norm_num [capped,endTime]
theorem cap_at (u : Clock) : capped (asNN u) = u := Subtype.ext (min_eq_left u.property.2)
theorem cap_mono : Monotone capped := fun _ _ h => min_le_min (NNReal.coe_le_coe.mpr h) le_rfl
theorem cap_cont : Continuous capped :=
  (NNReal.continuous_coe.min continuous_const).subtype_mk _

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration Clock m} {M Y : Clock → Ω → ℝ}

def held (F : Filtration Clock m) : Filtration ℝ≥0 m where
  seq t := F (capped t)
  mono' := F.mono'.comp cap_mono
  le' t := F.le _

theorem held_complete [F.IsComplete P] : (held F).IsComplete P :=
  ⟨fun _ h t => Filtration.IsComplete.measurableSet_of_null (𝓕:=F) h (capped t)⟩

theorem held_mart (hM : Martingale M F P) : Martingale (M ∘ capped) (held F) P where
  stronglyAdapted t := hM.stronglyAdapted (capped t)
  condExp_ae_eq h := hM.condExp_ae_eq (cap_mono h)

theorem held_super (hY : Supermartingale Y F P) :
    Supermartingale (Y ∘ capped) (held F) P where
  stronglyAdapted t := hY.stronglyAdapted (capped t)
  condExp_ae_le h := hY.condExp_ae_le (cap_mono h)
  integrable t := hY.integrable (capped t)

def clockRC (P : Measure Ω) (M : Clock → Ω → ℝ) :=
  ∀ᵐ ω ∂P, ∀ t : Clock, ContinuousWithinAt (fun s => M s ω) (Ici t) t

theorem held_rc (h : clockRC P M) (u : ℝ≥0) : RC P (M ∘ capped) u := by
  filter_upwards [h] with ω hw
  intro t _
  exact (hw (capped t)).comp cap_cont.continuousWithinAt (fun _ ht => cap_mono ht)

def clockTube (Y M : Clock → Ω → ℝ) (f : ℝ → ℝ) (R r : ℝ) :=
  {ω | ∀ t : Clock, (t:ℝ) ≤ r → f t ≤ Y t ω ∧ M t ω ≤ R}

theorem held_tube (Y M : Clock → Ω → ℝ) (f : ℝ → ℝ) (R : ℝ)
    {r : ℝ≥0} (hr : (r:ℝ) ≤ 2) :
    tube (Y ∘ capped) (M ∘ capped) (fun t => f (t:ℝ)) R r = clockTube Y M f R r := by
  ext ω
  constructor
  · intro h t ht
    have hh := h (asNN t) ht
    simpa only [Function.comp_apply,cap_at,coe_asNN] using hh
  · intro h t ht
    have hx : (t:ℝ) ≤ r := ht
    have he : (capped t : ℝ) = (t:ℝ) := min_eq_left (hx.trans hr)
    have hh := h (capped t) (he.trans_le hx)
    rw [he] at hh
    exact hh

variable [F.IsComplete P]
  {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {W : ℝ≥0 → Ξ → ℝ} {q C H R : ℝ}

/-- All time variables in the hypotheses and the event live on [0,2].
    The growth assumption is the sole additional estimate on the ordered pair.
    The process Y denotes the killed mass difference. -/
theorem finite_success (hW : IsBrownianReal W Q) (hq : 2 < q) (hc : 0 ≤ C)
    (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ J : ℕ, s J ≤ 1/4 →
      ∀ u : Clock, (1:ℝ)/2 ≤ u → (u:ℝ) ≤ 3/4 →
      ∀ (A : Set Ω) (law : Ω → Measure ℝ) (M Y : Clock → Ω → ℝ),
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
  letI : (held F).IsComplete P := held_complete
  obtain ⟨K₀,hK₀,ok⟩ := success_uniform (F:=held F) (P:=P) hW hq hc hH hR
  refine ⟨K₀,hK₀,?_⟩
  intro K hK J hJ u hu hu' A law M Y hM hY rm ry nm ny dom hs growth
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

#print axioms held_complete
#print axioms held_mart
#print axioms held_super
#print axioms held_rc
#print axioms held_tube
#print axioms finite_success
end DS5.Success

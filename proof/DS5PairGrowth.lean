import DS5PairCode

/-! Pass deterministic mass-biased estimates through the conditional law
    of the whole strong pair. The law is conditioned on the actual F0. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success
set_option maxHeartbeats 510000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance inhabitedCad : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Z : Ω → Pair} {A : Set Ω}
  {E : Type*} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}
  {X Y : Ω → State} {J : ℕ} {H R : ℝ}

def given (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (Z : Ω → Pair) :
    Ω → Measure Pair :=
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down (F 0)
  fun ω => condDistrib Z ULift.up P (ULift.up ω)

theorem conditional_read (mz : Measurable Z) (g : Pair → ℝ) (mg : Measurable g)
    (hi : Integrable (fun ω => g (Z ω)) P) :
    P[(fun ω => g (Z ω)) | F 0] =ᵐ[P] fun ω => ∫ p, g p ∂given P F Z ω := by
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down (F 0)
  have he : MeasurableSpace.comap (ULift.up : Ω → ULift.{0} Ω) inferInstance = F 0 := by
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down (F 0)) = _
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id
  have ma : Measurable (ULift.up : Ω → ULift.{0} Ω) :=
    Measurable.of_comap_le (he.trans_le (F.le 0))
  have h := condExp_ae_eq_integral_condDistrib ma mz.aemeasurable mg.stronglyMeasurable hi
  rw [he] at h
  exact h

theorem conditional_pos (mz : Measurable Z) (hn : 0 ≤ᵐ[P] process Z 2) :
    ∀ᵐ ω ∂P, 0 ≤ᵐ[given P F Z ω] diff 2 := by
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down (F 0)
  have ma : Measurable (ULift.up : Ω → ULift.{0} Ω) := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down (F 0)) ≤ _
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_id.trans_le (F.le 0)
  have h : ∀ᵐ p ∂(condDistrib Z ULift.up P ∘ₘ P.map (ULift.up : Ω → ULift.{0} Ω)),
      0 ≤ diff 2 p := by
    rw [condDistrib_comp_map ma.aemeasurable mz.aemeasurable]
    exact (ae_map_iff mz.aemeasurable (measurableSet_le measurable_const (diff_meas 2))).mpr hn
  exact ae_of_ae_map ma.aemeasurable (Measure.ae_ae_of_ae_comp h)

def PairLaw (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (Z : Ω → Pair) (A : Set Ω) (ρ : Measure E) (f : Reader E) (X Y : Ω → State) :=
  ∀ᵐ ω ∂P, ω ∈ A → given P F Z ω = ρ.map (readPair f (X ω) (Y ω))

def BiasedTube (ρ : Measure E) (f : Reader E) (x y : State) (m : ℝ)
    (J : ℕ) (H R : ℝ) :=
  3/4 ≤ (massBias (ρ.map (readPair f x y)) (diff 2) m).real (event J H R)

theorem pair_growth (mz : Measurable Z) (hM : Integrable (process Z 2) P)
    (hn : 0 ≤ᵐ[P] process Z 2) (hzero : ∀ᵐ ω ∂P, ω ∉ A → process Z 0 ω = 0)
    (hlaw : PairLaw P F Z A ρ f X Y)
    (hord : ∀ᵐ ω ∂P, ω ∈ A → 0 < process Z 0 ω ∧
      BiasedTube ρ f (X ω) (Y ω) (process Z 0 ω) J H R) :
    ∀ᵐ ω ∂P, 3 * process Z 0 ω / 4 ≤
      P[(tube (process Z) (process Z) (floorAt J H R) R (last J)).indicator (process Z 2) | F 0] ω := by
  have hi : Integrable (fun ω => pay J H R (Z ω)) P := by
    have hi' := hM.indicator (mz (event_meas J H R))
    exact hi'
  have hn' : 0 ≤ᵐ[P] (fun ω => pay J H R (Z ω)) := by
    filter_upwards [hn] with ω hω
    by_cases h : Z ω ∈ event J H R
    · rw [pay,indicator_of_mem h]
      exact hω
    · rw [pay,indicator_of_notMem h]
      exact le_rfl
  rw [← pay_eq]
  filter_upwards [conditional_read (F:=F) mz _ (pay_meas J H R) hi,
    conditional_pos (F:=F) mz hn,hlaw,hord,hzero,condExp_nonneg (m:=F 0) hn']
    with ω hw hpos eq ho hz hp
  by_cases hc : ω ∈ A
  · obtain ⟨hb,hb'⟩ := ho hc
    rw [hw,eq hc]
    rw [eq hc] at hpos
    exact weighted_lower hb (diff_meas 2) hpos (event_meas J H R) hb'
  rw [hz hc,mul_zero,zero_div]
  exact hp

#print axioms conditional_read
#print axioms conditional_pos
#print axioms pair_growth
end DS5.Success

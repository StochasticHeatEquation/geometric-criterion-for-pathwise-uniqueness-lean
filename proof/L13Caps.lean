import L13AnyRank

/- Time zero is handled separately. If either initial norm is too large,
   a zero stopping time turns the whole positive-time input off. The
   other four cuts use the actual space-time L² clocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv AnyRank.Stability
namespace AnyRank.Caps
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Rank (H)
set_option maxHeartbeats 700000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v w b : ScalarField Ω}
  {U : Set ℝ} {L : ℝ} {x : Ω → H} {σ : Ω → ℝ≥0}

def gate (T : ℝ≥0) (x : Ω → H) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if ‖x ω‖ ≤ n then T else 0

lemma gate_stop (hx : Measurable[F 0] x) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (liftTime (gate T x n)) := by
  intro t
  by_cases ht : T ≤ t
  · have hu : {ω | liftTime (gate T x n) ω ≤ (t : WithTop ℝ≥0)} = univ := by
      ext ω
      simp only [mem_ofPred_eq,liftTime,WithTop.coe_le_coe,mem_univ,iff_true,gate]
      split
      · exact ht
      exact bot_le
    rw [hu]
    exact MeasurableSet.univ
  have he : {ω | liftTime (gate T x n) ω ≤ (t : WithTop ℝ≥0)} =
      {ω | ‖x ω‖ ≤ (n:ℝ)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,liftTime,WithTop.coe_le_coe,mem_compl_iff,gate]
    split <;> simp_all
  rw [he]
  let : MeasurableSpace Ω := F 0
  exact F.mono (show (0:ℝ≥0) ≤ t from bot_le) _
    (measurableSet_le hx.norm measurable_const).compl

def stop (T : ℝ≥0) (x : Ω → H) (v w : ScalarField Ω) (n : ℕ) :=
  cut (cut (gate T x n) v n) w n

lemma stop_stop [F.IsRightContinuous] (hx : Measurable[F 0] x)
    (hv : PredictableField F v) (hw : PredictableField F w) (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (liftTime (stop T x v w n)) :=
  cut_stop (cut_stop (gate_stop hx T n) hv n) hw n

structure Bound (T : ℝ≥0) (x : Ω → H) (v w : ScalarField Ω)
    (σ : Ω → ℝ≥0) (n : ℕ) : Prop where
  time : ∀ ω, σ ω ≤ T
  start : ∀ ω, 0 < σ ω → ‖x ω‖ ≤ n
  field : ∀ ω, liftTime σ ω ≤ energyStop v n ω
  forcing : ∀ ω, liftTime σ ω ≤ energyStop w n ω

lemma bound (n : ℕ) (h : ∀ ω, σ ω ≤ stop T x v w n ω) :
    Bound T x v w σ n := by
  have ht (ω) : σ ω ≤ cut (gate T x n) v n ω :=
    (h ω).trans (cut_le _ _ _ _)
  have hi (ω) : σ ω ≤ gate T x n ω := (ht ω).trans (cut_le _ _ _ _)
  constructor
  · intro ω
    refine (hi ω).trans ?_
    unfold gate
    split
    · exact le_rfl
    exact bot_le
  · intro ω hω
    by_contra he
    have hz := hi ω
    rw [gate,ite_eq_right he] at hz
    exact hω.not_ge hz
  · intro ω
    have he : liftTime σ ω ≤ liftTime (cut (gate T x n) v n) ω := WithTop.coe_le_coe.mpr (ht ω)
    rw [cut_eq] at he
    exact he.trans (min_le_right ..)
  intro ω
  have he : liftTime σ ω ≤ liftTime (stop T x v w n) ω := WithTop.coe_le_coe.mpr (h ω)
  rw [stop,cut_eq] at he
  exact he.trans (min_le_right ..)

lemma high (v : ScalarField Ω) (ω : Ω) (h : pathEnergy v T ω ≠ ∞) :
    ∀ᶠ n : ℕ in atTop, (T : WithTop ℝ≥0) ≤ energyStop v n ω := by
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt h
  filter_upwards [eventually_ge_atTop m] with n hn
  by_contra! h'
  obtain ⟨s,hs,hns⟩ := (energyStop_lt_iff n ω T).mp h'
  exact hm.not_ge ((Nat.cast_le.mpr hn).trans (hns.le.trans (pathEnergy_mono v ω hs.le)))

lemma cover (x : Ω → H) (hv : Group16Stop.FieldL2 P F T v)
    (hw : Group16Stop.FieldL2 P F T w) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, stop T x v w n ω = T := by
  filter_upwards [path_finite hv,path_finite hw] with ω hv' hw'
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x ω‖
  filter_upwards [eventually_ge_atTop m,high v ω hv',high w ω hw'] with n hn he he'
  have hi : ‖x ω‖ ≤ (n:ℝ) := hm.le.trans (Nat.cast_le.mpr hn)
  apply WithTop.coe_injective
  change liftTime (stop T x v w n) ω = _
  rw [stop,cut_eq,cut_eq]
  simp only [liftTime,gate,ite_eq_left hi,min_eq_left he,min_eq_left he']

lemma multiplier (hb : Multiplier F U b L) (hσ : IsStoppingTime F (liftTime σ)) :
    Multiplier F U (stopField (liftTime σ) b) L := by
  refine ⟨hb.pred.stopField hσ,hb.nonneg,?_,?_⟩
  · intro t ω y
    unfold stopField
    split
    · exact hb.bound _ _ _
    rw [norm_zero]
    exact hb.nonneg
  intro t ω y hy
  unfold stopField
  split
  · exact hb.supp _ _ _ hy
  exact rfl

lemma cost_le (v : ScalarField Ω) (n : ℕ) (h : ∀ ω, liftTime σ ω ≤ energyStop v n ω) (ω : Ω) :
    (∫⁻ s : ℝ, ∫⁻ y, ‖zeroExtendField (stopField (liftTime σ) v) (s,ω,y) ^ 2‖ₑ) ≤ n := by
  refine le_trans ?_ (stopped_pathEnergy_le v n ω)
  apply lintegral_mono
  intro s
  apply lintegral_mono
  intro y
  by_cases ha : 0 ≤ s
  · by_cases he : 0 < s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω
    · simp only [zeroExtendField,ite_eq_left ha,stopField,ite_eq_left he,
        ite_eq_left (And.intro he.1 (he.2.trans (h ω))),le_refl]
    simp only [zeroExtendField,ite_eq_left ha,stopField,ite_eq_right he,
      eNorm_pow,eNorm_zero,zero_pow (by decide : 2 ≠ 0),zero_le]
  simp only [zeroExtendField,ite_eq_right ha,le_refl]

end AnyRank.Caps
#check AnyRank.Caps.cover
#print axioms AnyRank.Caps.bound
#print axioms AnyRank.Caps.cover
#print axioms AnyRank.Caps.cost_le

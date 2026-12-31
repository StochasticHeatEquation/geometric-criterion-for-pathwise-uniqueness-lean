import Unified.Theory07.PathLaw

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {Q : Measure PathR} [IsProbabilityMeasure Q]

/-- One closed time segment with an open spatial interval. -/
structure Leg where
  d : ℝ≥0
  r : ℝ

def alive (b : Leg) (x : ℝ) (w : PathR) : Prop :=
  ∀ t ≤ b.d, |x + w t| < b.r

def through : List Leg → ℝ → PathR → Prop
  | [],_,_ => True
  | b :: l,x,w => alive b x w ∧ through l (x + w b.d) (future b.d w)

theorem alive_open (b : Leg) : IsOpen {z : ℝ × PathR | alive b z.1 z.2} := by
  let F := fun z : (ℝ × PathR) × Iic b.d => |z.1.1 + z.1.2 z.2.val|
  have hF : Continuous F := by unfold F; fun_prop
  have e : {z : ℝ × PathR | alive b z.1 z.2}ᶜ = Prod.fst '' (F ⁻¹' Ici b.r) := by
    ext z
    simp [alive,F]
  have : CompactSpace (Iic b.d) := isCompact_iff_compactSpace.mp (compact_times b.d)
  rw [← isClosed_compl_iff,e]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_Ici.preimage hF)

theorem through_meas (l : List Leg) : MeasurableSet {z : ℝ × PathR | through l z.1 z.2} := by
  induction l with
  | nil => simp [through]
  | cons b l ih =>
    have hm : Measurable (fun z : ℝ × PathR => (z.1 + z.2 b.d,future b.d z.2)) :=
      (measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)).prodMk
        ((future_meas _).comp measurable_snd)
    exact (alive_open b).measurableSet.inter (hm ih)

def weight (Q : Measure PathR) (l : List Leg) (x : ℝ) :=
  Q {w | through l x w}

theorem weight_meas (l : List Leg) : Measurable (weight Q l) :=
  measurable_measure_prodMk_left (through_meas l)

/-- The measure row from the endpoint restricted to the window's live paths. -/
def row (Q : Measure PathR) (b : Leg) (x : ℝ) : Measure ℝ :=
  (Q.restrict {w | alive b x w}).map (fun w => x + w b.d)

def splitEvent (b : Leg) (l : List Leg) (x : ℝ) : Set (PathR × PathR) :=
  {z | alive b x z.1 ∧ through l (x + z.1 b.d) z.2}

theorem split_meas (b : Leg) (l : List Leg) (x : ℝ) : MeasurableSet (splitEvent b l x) := by
  have hm : Measurable (fun z : PathR × PathR => (x + z.1 b.d,z.2)) :=
    (measurable_const.add ((ContinuousMap.measurable_eval _).comp measurable_fst)).prodMk measurable_snd
  exact (measurable_fst (measurable_prodMk_left (x := x) (alive_open b).measurableSet)).inter
    (hm (through_meas l))

theorem past_alive (b : Leg) (x : ℝ) (w : PathR) :
    alive b x (past b.d w) ↔ alive b x w := by
  unfold alive
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  simp [past,min_eq_left ht]

theorem weight_split (h : IsBrownianReal coord Q) (b : Leg) (l : List Leg) (x : ℝ) :
    weight Q (b::l) x = ∫⁻ y, weight Q l y ∂row Q b x := by
  have hs := split_meas b l x
  have hf := (past_meas b.d).prodMk (future_meas b.d)
  have he : {w | through (b::l) x w} =
      (fun w => (past b.d w,future b.d w)) ⁻¹' splitEvent b l x := by
    ext w
    change through (b::l) x w ↔ alive b x (past b.d w) ∧
      through l (x + past b.d w b.d) (future b.d w)
    rw [past_alive]
    simp [through,past]
  change Q {w | through (b::l) x w} = _
  rw [he,← Measure.map_apply hf hs,split_paths h,Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) (past_meas b.d)]
  unfold row
  rw [lintegral_map (weight_meas (Q := Q) l) (show Measurable (fun w : PathR => x + w b.d) from measurable_const.add (ContinuousMap.measurable_eval b.d)),
    ← lintegral_indicator (show MeasurableSet {w | alive b x w} from measurable_prodMk_left (x := x) (alive_open b).measurableSet)]
  apply lintegral_congr
  intro w
  have e : Prod.mk (past b.d w) ⁻¹' splitEvent b l x =
      {v | alive b x w ∧ through l (x + w b.d) v} := by
    ext v
    change (alive b x (past b.d w) ∧ through l (x + past b.d w b.d) v) ↔ _
    rw [past_alive]
    simp [past]
  rw [e]
  by_cases ha : alive b x w
  · rw [indicator_of_mem (show w ∈ {w | alive b x w} from ha)]
    simp [ha,weight]
  · rw [indicator_of_notMem (show w ∉ {w | alive b x w} from ha)]
    simp [ha]

def composeOne (R : Leg → ℝ → Measure ℝ) : List Leg → ℝ → ℝ≥0∞
  | [],_ => 1
  | b::l,x => ∫⁻ y, composeOne R l y ∂R b x

theorem markov_list (h : IsBrownianReal coord Q) (l : List Leg) :
    weight Q l = composeOne (row Q) l := by
  induction l with
  | nil => funext x; simp [weight,through,composeOne]
  | cons b l ih =>
    funext x
    rw [weight_split h,ih,composeOne]

#print axioms alive_open
#print axioms through_meas
#print axioms weight_meas
#print axioms split_meas
#print axioms past_alive
#print axioms weight_split
#print axioms markov_list
end Unified.Theory07.Killing

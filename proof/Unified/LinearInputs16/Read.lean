import Unified.LinearInputs16.Base
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C η : ℝ} {A : Heat}

open Metric TopologicalSpace

/-- Only the adaptation of scalar integrals from the martingale premise is
needed beyond the Stop laws. No path regularity or augmented filtration. -/
def ScalarAdapted (B : Integral P F T) : Prop :=
  ∀ f, FieldL2 P F T f → ∀ t ≤ T, Measurable[F t] (B.scalar f t)

namespace Past
/- The geometry from Local20.PastBall, with the full-plane metric. -/
def radius (n : ℕ) := 1 / ((n:ℝ) + 1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def window (n : ℕ) (p : Plane) : Set Plane :=
  Ioo (p.1 - 3 * radius n) (p.1 - 2 * radius n) ×ˢ Ioo (p.2 - radius n) (p.2 + radius n)

theorem found (n : ℕ) (p : Plane) : ∃ i, denseSeq Plane i ∈ window n p := by
  have h := radius_pos n
  exact (denseRange_denseSeq Plane).exists_mem_open (isOpen_Ioo.prod isOpen_Ioo)
    ((nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith)))

open scoped Classical in
def center (n : ℕ) (p : Plane) := denseSeq Plane (Nat.find (found n p))

theorem center_mem (n : ℕ) (p : Plane) : center n p ∈ window n p := by
  classical
  exact Nat.find_spec (found n p)

theorem center_close (n : ℕ) (p : Plane) :
    p ∈ closedBall (center n p) (3 * radius n) := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := center_mem n p
  have h := radius_pos n
  rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith

def cutoff (n : ℕ) (q : Plane) := (q.1 + radius n).toNNReal

theorem strictly_past (n : ℕ) (p : Plane) (hp : 0 < p.1) :
    (cutoff n (center n p) : ℝ) < p.1 := by
  have hh := (center_mem n p).1.2
  have h := radius_pos n
  change max ((center n p).1 + radius n) 0 < p.1
  exact max_lt (by linarith) hp


private theorem gate {s : ℝ≥0} {g : Ω → ℝ} (h : Measurable[F s] g) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω => if s < z.1 then g z.2 else 0) := by
  intro A hA
  have hs := measurableSet_predictable_Ioi_prod (h hA)
  have ht := measurableSet_predictable_Ioi_prod (𝓕 := F) (i := s) MeasurableSet.univ
  by_cases hz : 0 ∈ A
  · convert hs.union ht.compl using 1
    ext z
    by_cases he : s < z.1 <;> simp [he,hz]
  · convert hs using 1
    ext z
    by_cases he : s < z.1 <;> simp [he,hz]


def ballTest (n : ℕ) (q : Plane) : Space :=
  indicatorConstLp (s := closedBall q (radius n)) 2 measurableSet_closedBall measure_closedBall_lt_top.ne (1:ℝ)
lemma read_ball (n : ℕ) (q : Plane) (Y : Space) :
    ⟪past (cutoff n q) (ballTest n q),Y⟫ = ∫ p in closedBall q (radius n), Y p := by
  rw [past_inner,ballTest,L2.inner_indicatorConstLp_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall,ae_restrict_of_ae
    (past_ae (cutoff n q) Y)] with p hp he
  rw [he]
  apply indicator_of_mem
  have hd : |p.1 - q.1| ≤ radius n := by
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq] at hp
    exact (max_le_iff.mp hp).1
  exact le_trans (show p.1 ≤ q.1 + radius n by linarith [(abs_le.mp hd).2]) (Real.le_coe_toNNReal _)

variable (B : Integral P F T) (A : Heat) (b u : ScalarField Ω)

def readAt (n : ℕ) (q : Plane) (ω : Ω) :=
  if cutoff n q ≤ T then (volume.real (closedBall q (radius n)))⁻¹ *
    B.scalar (coord (past (cutoff n q) (ballTest n q)) (drive A T b u)) (cutoff n q) ω else 0

lemma known (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (ha : ScalarAdapted B)
    (n : ℕ) (q : Plane) : Measurable[F (cutoff n q)] (readAt B A b u n q) := by
  unfold readAt
  by_cases h : cutoff n q ≤ T
  · simp only [ite_eq_left h]
    exact measurable_const.mul (ha _ ((hu.drive_input A hb).coord_mem _) _ h)
  · simp only [ite_eq_right h]; exact measurable_const

lemma exactAt (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (n : ℕ) (q : Plane) :
    ∀ᵐ ω ∂P, cutoff n q ≤ T → readAt B A b u n q ω =
      ⨍ p in closedBall q (radius n), B.vector (drive A T b u) T ω p := by
  by_cases h : cutoff n q ≤ T
  · let t := cutoff n q
    let x := ballTest n q
    let f := coord (past t x) (drive A T b u)
    have he : stopField (liftTime (fun _ : Ω => t)) f = f := by
      funext s ω y
      by_cases hst : t < s
      · have hz : f s ω y = 0 := past_drive A x b u T t s ω y hst
        rw [stopField, hz, ite_self]
      by_cases hs : 0 < s
      · rw [stopField, liftTime, ite_eq_left (And.intro hs (WithTop.coe_le_coe.mpr (le_of_not_gt hst)))]
      · simp [stopField,hs,f,coord,drive]
    have hg := hu.drive_input A hb
    have hh := B.stop f (hg.coord_mem _) (fun _ => t) (isStoppingTime_const _ _) (fun _ => h)
    rw [he] at hh
    filter_upwards [hh,B.test _ hg (past t x)] with ω hs hr _
    rw [readAt,ite_eq_left h,setAverage_eq,smul_eq_mul,← read_ball,hr,hs]
  · exact ae_of_all _ fun _ ht => False.elim (h ht)

def sample (n : ℕ) (t : ℝ≥0) (ω : Ω) (x : ℝ) :=
  let q := center n (t,x)
  if cutoff n q < t then readAt B A b u n q ω else 0

lemma sample_pred (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (ha : ScalarAdapted B) (n : ℕ) :
    PredictableField F (sample B A b u n) := by
  have h := known B A b u hb hu ha n
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let point := fun z : (ℝ≥0 × Ω) × ℝ => ((z.1.1:ℝ),z.2)
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => (z.1.1:ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst)
  let G := fun i (z : (ℝ≥0 × Ω) × ℝ) =>
    if cutoff n (denseSeq Plane i) < z.1.1 then readAt B A b u n (denseSeq Plane i) z.1.2 else 0
  have hg (i) : Measurable (G i) := (gate (h (denseSeq Plane i))).comp measurable_fst
  apply Measurable.find (p := fun i z => denseSeq Plane i ∈ window n (point z))
    hg _ (fun z => found n (point z))
  intro i
  exact ((measurableSet_lt (ht.sub measurable_const) measurable_const).inter
    (measurableSet_lt measurable_const (ht.sub measurable_const))).inter
      ((measurableSet_lt (measurable_snd.sub measurable_const) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_snd.add measurable_const)))



def field : ScalarField Ω := fun t ω x => limUnder atTop (fun n => sample B A b u n t ω x)

lemma field_pred (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (ha : ScalarAdapted B) :
    PredictableField F (field B A b u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm (n) : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => sample B A b u n z.1.1 z.1.2 z.2) :=
    sample_pred B A b u hb hu ha n
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (hm n).stronglyMeasurable)).measurable

lemma field_eq (hb : Multiplier F D b L) (hu : FieldL2 P F T u) :
    ∀ᵐ ω ∂P, slice (field B A b u) ω =ᵐ[Clock.spaceTime T] B.vector (drive A T b u) T ω := by
  classical
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr
    (fun i => exactAt B A b u hb hu n (denseSeq Plane i)))] with ω hw
  let Y := B.vector (drive A T b u) T ω
  have hl := IsUnifLocDoublingMeasure.ae_tendsto_average volume
    ((Lp.memLp Y).locallyIntegrable (by norm_num)) 3
  have ht : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall radius_pos⟩
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae hl, ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp h
  have hv := hp (fun n => center n p) radius ht (Eventually.of_forall fun n => center_close n p)
  apply Tendsto.limUnder_eq
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  have hs := strictly_past n p h.1
  have h1 : cutoff n (center n p) < p.1.toNNReal :=
    NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ h.1.le]; exact hs)
  simp only [sample,Real.coe_toNNReal _ h.1.le,Prod.mk.eta,ite_eq_left h1]
  exact (hw n (Nat.find (found n p)) (NNReal.coe_le_coe.mp (hs.le.trans h.2))).symm

lemma field_maps (hb : Multiplier F D b L) (hu : FieldL2 P F T u) (ha : ScalarAdapted B) :
    FieldL2 P F T (field B A b u) := by
  refine ⟨field_pred B A b u hb hu ha,?_⟩
  filter_upwards [field_eq B A b u hb hu] with ω he
  exact ((Lp.memLp _).mono_measure (time_le T)).ae_eq he.symm
end Past
end Unified.LinearInputs16


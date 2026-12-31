import Unified.DotTakeover.Zoom.Costs
import Unified.DotTakeover.OriginalJumpPaths05
import Unified.RegularEndpointMoment

open MeasureTheory Set Filter Topology TopologicalSpace Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Zoom
open Unified.Local17.Physical (FM powerIndex focus)
open scoped NNReal ENNReal
noncomputable section
namespace Unified.DotTakeover.Zoom
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
  {α γ j q M : ℝ} {d : ClockRoot.Driver P F α} {B : Fixed α}
  {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem adapted (h : SchemePath d B.scheme γ μ X u) : Adapted F X := by
  cases d with
  | white W =>
    change SHEClosed.Actual.Tight.Series.WhitePath W B.scheme γ μ X u at h
    exact h.data.adapted
  | marked D =>
    change SHEClosed.Actual.Tight.Series.MarkedPath D B.scheme γ μ X u at h
    exact h.data.adapted

def read (X : Paths.Process Ω) (l k t x v : ℝ) (z : Ω) :=
  l^(-k) * HeatStart.evolve (X v.toNNReal z) (127*l+(t-v)) x

def miss (X : Paths.Process Ω) (l k t x a e H : ℝ) : Set Ω :=
  {z | ∃ v ∈ Icc a e, H < |read X l k t x v z - read X l k t x a z| /
    (1+read X l k t x a z)}

omit m in
theorem read_nonneg {l : ℝ} (hl : 0 < l) (X : Paths.Process Ω) (k t x v : ℝ) (z : Ω) :
    0 ≤ read X l k t x v z :=
  mul_nonneg (Real.rpow_nonneg hl.le _) (HeatStart.nonneg _ _ _)

omit [F.IsRightContinuous] in
theorem read_meas (h : Adapted F X) {l a t : ℝ} (hl : 0 < l) (hat : a ≤ t) (k x : ℝ) :
    Measurable[F a.toNNReal] (read X l k t x a) := by
  let := F a.toNNReal
  exact measurable_const.mul (Shift.Endpoint.measurable_evolve (h a.toNNReal)
    (show 0 < 127*l+(t-a) by linarith) x)

theorem miss_meas (h : SchemePath d B.scheme γ μ X u)
    {l a e t : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (he : a < e) (het : e ≤ t) (k x H : ℝ) :
    MeasurableSet[F e.toNNReal] (miss X l k t x a e H) := by
  let g (v : ℝ) (z : Ω) := |read X l k t x v z - read X l k t x a z| /
    (1+read X l k t x a z)
  have mg (v : ℝ) (hv : v ∈ Icc a e) :
      MeasurableSet[F e.toNNReal] {z | H < g v z} := by
    have ma := (read_meas (adapted h) hl (he.le.trans het) k x).mono
      (F.mono (Real.toNNReal_mono he.le)) le_rfl
    have mv := (read_meas (adapted h) hl (hv.2.trans het) k x).mono
      (F.mono (Real.toNNReal_mono hv.2)) le_rfl
    let := F e.toNNReal
    exact measurableSet_lt measurable_const (((mv.sub ma).norm).div (measurable_const.add ma))
  let r := denseSeq ℝ≥0
  let C := {z | H < g e z} ∪
    ⋃ n : ℕ, ⋃ (_ : (r n : ℝ) ∈ Icc a e), {z | H < g (r n) z}
  have mc : MeasurableSet[F e.toNNReal] C :=
    (mg e ⟨he.le,le_rfl⟩).union (MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun hn => mg _ hn)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) mc
  apply eventuallyEqSet_iff.2
  filter_upwards [nonnegative_heat_jumps h] with z hz
  constructor
  · rintro ⟨v,hv,gt⟩
    rcases hv.2.eq_or_lt with eq | lt
    · subst v
      exact Or.inl gt
    have v0 := ha.trans hv.1
    have ve : v.toNNReal < e.toNNReal := by
      apply NNReal.coe_lt_coe.mp
      rwa [Real.coe_toNNReal _ v0,Real.coe_toNNReal _ (v0.trans lt.le)]
    let R := 127*l+t
    have hr : (v.toNNReal:ℝ) < R := by rw [Real.coe_toNNReal _ v0]; unfold R; linarith
    have cont := (hz.2.2 R (by unfold R; linarith) x v.toNNReal hr).1.tendsto
    let G (s : ℝ≥0) := |l^(-k)*Original05.probe (fun a => X a z) R x s -
      read X l k t x a z| / (1+read X l k t x a z)
    have eq (s : ℝ≥0) : G s = g s z := by
      simp only [G,g,read,R,Original05.probe,Real.toNNReal_coe,add_sub_assoc]
    have gt' : H < G v.toNNReal := by
      rw [eq,Real.coe_toNNReal _ v0]
      exact gt
    have con : Tendsto G (𝓝[>] v.toNNReal) (𝓝 (G v.toNNReal)) :=
      ((tendsto_const_nhds.mul cont).sub tendsto_const_nhds).abs.div_const _
    obtain ⟨u',hu',sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (con.eventually (lt_mem_nhds gt'))
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min hu' ve))
    have hu := lt_min_iff.mp hn.2
    have c : v < (r n:ℝ) := by
      simpa only [Real.coe_toNNReal _ v0] using NNReal.coe_lt_coe.mpr hn.1
    have b : (r n:ℝ) < e := by
      simpa only [Real.coe_toNNReal _ (v0.trans lt.le)] using NNReal.coe_lt_coe.mpr hu.2
    have p : H < G (r n) := sub ⟨hn.1,hu.1⟩
    rw [eq] at p
    exact Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨hv.1.trans c.le,b.le⟩,p⟩⟩)
  · rintro (fin|mid)
    · exact ⟨e,⟨he.le,le_rfl⟩,fin⟩
    obtain ⟨n,h'⟩ := mem_iUnion.mp mid
    obtain ⟨hn,p⟩ := mem_iUnion.mp h'
    exact ⟨_,hn,p⟩

theorem time_change {l a v : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hav : a ≤ v) :
    l.toNNReal * ((a/l).toNNReal + ((v-a)/l).toNNReal) = v.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_add,Real.coe_toNNReal _ hl.le,
    Real.coe_toNNReal _ (div_nonneg ha hl.le),
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hav) hl.le),
    Real.coe_toNNReal _ (ha.trans hav),mul_add,mul_div_cancel₀ _ hl.ne',
    mul_div_cancel₀ _ hl.ne']; ring

theorem time_start {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    l.toNNReal * (a/l).toNNReal = a.toNNReal := by
  simpa only [sub_self,zero_div,Real.toNNReal_zero,add_zero] using time_change hl ha le_rfl

omit m in
theorem read_scaled (X : Paths.Process Ω) {l a t v : ℝ} (hl : 0 < l) (ha : 0 ≤ a)
    (hav : a ≤ v) (hvt : v ≤ t) (k x : ℝ) (z : Ω) :
    HeatStart.evolve
      (process l.toNNReal k x X ((a/l).toNNReal + ((v-a)/l).toNNReal) z)
      (127+(t-a)/l-(v-a)/l) 0 = read X l k t x v z := by
  have mono := div_le_div_of_nonneg_right (sub_le_sub hvt (le_refl a)) hl.le
  have hp : 0 < 127+(t-a)/l-(v-a)/l := by linarith
  rw [process,time_change hl ha hav,Unified.Local17.Zoom.evolve (Real.toNNReal_pos.mpr hl) hp,
    Real.coe_toNNReal _ hl.le,mul_zero,add_zero,read]
  rw [show l*(127+(t-a)/l-(v-a)/l) = 127*l+(t-v) by
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne']
    ring]

/-- The ancestor can be any physical scale l. Neither its starting
    state nor its terminal state has to be in a box. -/
theorem clock_cost (short : ShortAt.{v} α γ j q M) (hq : 0 < q)
    (h : SchemePath d B.scheme γ μ X u)
    {l a e t H : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (he : a < e) (het : e ≤ t)
    (hlen : t-a ≤ l) (hH : 0 < H) (x : ℝ) :
    Cost P (F a.toNNReal) (miss X l (powerIndex α γ) t x a e H)
      (M*((e-a)/l)^(c₀ α j q)/H^q) := by
  let T := l.toNNReal
  let k := powerIndex α γ
  let R := (a/l).toNNReal
  have ht : 0 < T := Real.toNNReal_pos.mpr hl
  have he' := div_pos (sub_pos.mpr he) hl
  have rem := (div_le_one hl).mpr hlen
  have le := div_le_div_of_nonneg_right (sub_le_sub het (le_refl a)) hl.le
  obtain ⟨d',sol⟩ := scheme_scaled ht x B h
  obtain ⟨W,i,w⟩ := short (d:=d') (scaled ht k x B) sol R (127+(t-a)/l) ((e-a)/l) 0
    he' (le.trans rem) (by linarith) (by linarith)
  have start (z : Ω) : HeatStart.evolve (process T k x X R z) (127+(t-a)/l) 0 =
      read X l k t x a z := by
    simpa only [sub_self,zero_div,Real.toNNReal_zero,add_zero,sub_zero] using
      read_scaled X hl ha le_rfl (he.le.trans het) k x z
  have cut : changed F ht R = F a.toNNReal := congrArg F (time_start hl ha)
  apply markov i (Real.rpow_pos_of_pos hH _)
  filter_upwards [w] with z hz
  refine ⟨hz.1,?_,by rw [← cut]; exact hz.2.1⟩
  rintro ⟨v',hv,fail⟩
  have r := hz.2.2 ((v'-a)/l) ⟨div_nonneg (sub_nonneg.mpr hv.1) hl.le,
    div_le_div_of_nonneg_right (sub_le_sub hv.2 (le_refl a)) hl.le⟩
  rw [start,read_scaled X hl ha hv.1 (hv.2.trans het)] at r
  exact (Real.rpow_le_rpow hH.le fail.le hq.le).trans r

end Unified.DotTakeover.Zoom

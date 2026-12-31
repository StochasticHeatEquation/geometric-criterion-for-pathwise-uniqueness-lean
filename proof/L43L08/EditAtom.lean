import L43L08.LowStop
import L43L08.MarkedPair
import CMPhysicalRecord

/-! One physical jump-size increment. The amplitude is a predictable
pre-insertion value. A non-low first point produces no insertion. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Stable
open scoped NNReal ENNReal Unified.Conv
namespace DotCM.Order43
open Classical DotCM.Gate
open Unified.Local17.Zoom.Jump (markUnit mark_unit_pos)
open Unified.Theory10 SHEUnified.R2
open Unified.Local16.Strong (Fixed)
open SHEClosed.Actual (amplitude amplitude_pred)
set_option maxHeartbeats 2000000
variable {a : Index} {c : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (D : MarkedPRM a P F) {h T : ℝ≥0} {u v : Paths.Field Ω} {γ : ℝ}

/-- Measurability of the unmasked original field at all points up to t. -/
theorem clip_pred (hu : Paths.PredictableField F.predictable u) (t : ℝ≥0) :
    Measurable[(F t).prod inferInstance]
      (fun p : Ω × Point => (u (min p.2.1 t) p.1 p.2.2.1 : ℝ)) := by
  let : MeasurableSpace Ω := F t
  let k (p : Ω × Point) : Iic t := ⟨min p.2.1 t,min_le_right p.2.1 t⟩
  have mk : Measurable k := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp (mk.prodMk measurable_fst)
  exact NNReal.continuous_coe.measurable.comp (hu.comp (hm.prodMk measurable_snd.snd.fst))

def increment (a : Index) (h : ℝ≥0) (c r : ℝ) :=
  markUnit a h * unrank a c (rank a c (r / markUnit a h) + 1/2) - r

theorem inc_meas (a : Index) (h : ℝ≥0) (c : ℝ) : Measurable (increment a h c) :=
  (measurable_const.mul ((unrank_meas a c).comp
    (((rank_meas a c).comp (measurable_id.div_const _)).add_const _))).sub measurable_id

theorem inc_pos (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) {ν : Measure Point} {p : Point}
    (hp : first (actualBand a s hh x hc) p ν) (hl : rank a c (p.2.2 / markUnit a h) < 1/2) :
    0 < increment a h c p.2.2 :=
  sub_pos.mpr ((div_lt_iff₀' (mark_unit_pos a hh)).mp (physical_low s hh x hc hp hl).1)

def pointMass (r y : ℝ) : FiniteMeasure ℝ :=
  ⟨ENNReal.ofReal r • Measure.dirac y,⟨by simp⟩⟩

theorem pointMass_meas {r y : Ω → ℝ} (hr : Measurable r) (hy : Measurable y) :
    Measurable (fun ω => pointMass (r ω) (y ω)) := by
  have hm : Measurable (fun ω => (pointMass (r ω) (y ω)).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro E he
    change Measurable (fun ω => (ENNReal.ofReal (r ω) • Measure.dirac (y ω)) E)
    simp only [smul_apply,smul_eq_mul,Measure.dirac_apply' _ he]
    exact hr.ennreal_ofReal.mul ((measurable_const.indicator he).comp hy)
  exact hm.subtype_mk

def impulse (a : Index) (h : ℝ≥0) (c : ℝ) (u : Paths.Field Ω) (z : Ω × Point) :=
  (u z.2.1 z.1 z.2.2.1 : ℝ) * increment a h c z.2.2.2

variable [F.IsComplete P]
def editTable (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hu : Paths.PredictableField F.predictable u) : Inserts F 1 where
  time _ := lowTime D s hh x hc
  stop _ := low_stop D s hh x hc
  mass _ ω := pointMass (sample D s hh x hc (impulse a h c u) 0 ω)
    (sample D s hh x hc (fun v => v.2.2.1) 0 ω)
  known _ := by
    apply pointMass_meas (m:=(low_stop D s hh x hc).measurableSpace)
    · apply sample_known
      intro t
      refine ⟨fun z => (u (min z.2.1 t) z.1 z.2.2.1 : ℝ) * increment a h c z.2.2.2,
        (clip_pred hu t).mul ((inc_meas a h c).comp measurable_snd.snd.snd),?_⟩
      intro ω p _ ht
      simp only [impulse,min_eq_left ht]
    · apply sample_known
      exact fun t => ⟨fun z => z.2.2.1,measurable_snd.snd.fst,fun _ _ _ _ => rfl⟩

def addedHeat (T : ℝ≥0) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hu : Paths.PredictableField F.predictable u) :=
  givenField (T:=T) none (fun _ => 0) (.inserted .empty (editTable D s hh x hc hu))

theorem no_edit (T s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hu : Paths.PredictableField F.predictable u) {ω : Ω}
    (he : D.N ω ∉ beforeLow a s hh x hc) (q : ℝ × ℝ) :
    addedHeat D T s hh x hc hu ω q = 0 := by
  simp [addedHeat,givenField,beforeInput,startKernel,editTable,lowTime,he]
  exact fun ht => (not_top_lt ht).elim

theorem at_edit (T s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hu : Paths.PredictableField F.predictable u) {ω : Ω} {p : Point}
    (hp : first (actualBand a s hh x hc) p (D.N ω)) (hl : rank a c (p.2.2 / markUnit a h) < 1/2)
    (q : ℝ × ℝ) :
    addedHeat D T s hh x hc hu ω q =
      if p.1 < q.1.toNNReal then
        ((u p.1 ω p.2.1 : ℝ) * increment a h c p.2.2) *
          stableKernel none (q.1 - p.1) p.2.1 q.2
      else 0 := by
  have ht : (p.1 : WithTop ℝ≥0).untopA = p.1 :=
    WithTop.untopA_eq_untop (show (p.1 : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  have hf := sample_eq D s hh x hc (impulse a h c u) 0 ω hp hl
  have hy := sample_eq D s hh x hc (fun v => v.2.2.1) 0 ω hp hl
  simp [addedHeat,givenField,beforeInput,editTable,
    lowTime_hit D s hh x hc ω hp hl,hf,hy,impulse,
    insertedKernel,startKernel,pointMass,integral_smul_measure,integral_dirac,
    smul_eq_mul]
  rw [ENNReal.toReal_ofReal (inc_pos s hh x hc hp hl).le]
  erw [ht,WithTop.coe_lt_coe]
  rfl

end DotCM.Order43

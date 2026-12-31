import Unified.DotTakeover.TerminalInterval.ActualTerminal35
import Unified.DotTakeover.Group12.Weighted
import Unified.Laplace30.Biased
import Dot03Bridge.Group13Adapter

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.TerminalInterval
open Unified.Local17.Physical (powerIndex)
open SHEUnified.Group12.Count (miss count weighted_high_count)
open scoped NNReal ENNReal
namespace Unified.AncestorGridTail
universe v

/-- The heat at half the remaining horizon, compared with a fixed lower state.
    The lower state will be random only after the independent-input read. -/
def falls (l k : ℝ) (h : ℝ≥0) (y : ℝ) (σ η : State) : ℝ :=
  {z : State | level k h y z < l * level k (2*h) y σ}.indicator (fun _ => (1:ℝ)) η

theorem falls_meas (l k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) :
    Measurable (fun z : State × State => falls l k h y z.1 z.2) := by
  have hm : MeasurableSet {z : State × State | level k h y z.2 < l * level k (2*h) y z.1} :=
    measurableSet_lt ((level_meas k hh y).comp measurable_snd)
      (measurable_const.mul ((level_meas k (show 0 < 2*h by positivity) y).comp measurable_fst))
  exact (show Measurable (fun _ : State × State => (1:ℝ)) from measurable_const).indicator hm

theorem falls_range (l k : ℝ) (h : ℝ≥0) (y : ℝ) (σ η : State) :
    falls l k h y σ η ∈ Icc (0:ℝ) 1 := by
  unfold falls
  by_cases e : level k h y η < l * level k (2*h) y σ <;> simp [e]

theorem falls_norm (l k : ℝ) (h : ℝ≥0) (y : ℝ) (σ η : State) :
    ‖falls l k h y σ η‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (falls_range _ _ _ _ _ _).1]
  exact (falls_range _ _ _ _ _ _).2

theorem falls_down (l k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) (σ η ν : State)
    (ho : ν.toMeasure ≤ η.toMeasure) :
    falls l k h y σ η ≤ falls l k h y σ ν := by
  have hn : level k h y ν ≤ level k h y η :=
    mul_le_mul_of_nonneg_left (HeatStart.mono ν ho (NNReal.coe_pos.mpr hh) y)
      (Real.rpow_nonneg h.coe_nonneg _)
  by_cases e : level k h y η < l * level k (2*h) y σ
  · simp [falls,e,hn.trans_lt e]
  · exact le_trans (by simp [falls,e] : falls l k h y σ η ≤ 0) (falls_range _ _ _ _ _ _).1

theorem miss_subset {Ω : Type v} [MeasurableSpace Ω] (Y : Paths.Process Ω) (σ : State)
    (l k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) (ht : 0 < 2*h) :
    {w | level k h y (Y h w) < l * level k (2*h) y σ} ⊆
      Dot03Bridge.dropEvent Y ht y ((l/(2:ℝ)^k) * HeatStart.evolve σ (2*h : ℝ≥0) y) := by
  intro w hw
  have a : h < 2*h := by simpa only [two_mul] using (lt_add_of_pos_left h hh)
  let A := fun s : Icc (0:ℝ≥0) (2*h) => Dot03Bridge.bridge Y ht y s.val w
  have ba : BddBelow (range A) := ⟨0,by
    rintro _ ⟨s,rfl⟩
    exact Dot03Bridge.bridge_nonneg _ _ _ _ _⟩
  have e : ((2*h : ℝ≥0):ℝ) - h = h := by push_cast; ring
  have he : A ⟨h,bot_le,a.le⟩ = HeatStart.evolve (Y h w) h y := by
    simp only [A,Dot03Bridge.bridge,ite_eq_left a,Local18.Backward.Pinned.back,e]
  refine (ciInf_le ba ⟨h,bot_le,a.le⟩).trans (he.trans_le ?_)
  have hs : (((2*h : ℝ≥0):ℝ))^(-k) = (2:ℝ)^(-k) * (h:ℝ)^(-k) := by
    push_cast
    exact Real.mul_rpow (by norm_num) h.coe_nonneg
  change level k h y (Y h w) < l * level k (2*h) y σ at hw
  unfold level at hw
  rw [hs,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hw
  have hpos : 0 < (h:ℝ)^(-k) := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hh) _
  apply le_of_mul_le_mul_left _ hpos
  exact (le_of_lt hw).trans_eq (by rw [div_eq_mul_inv]; ring)

def OrdinaryTail (α γ l p C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Y : Paths.Process Ω} {z : Paths.Field Ω} {σ : State}
    {d : ClockRoot.Driver P F α} {b : SHEClosed.Conditional.Scheme α},
    SchemePath d b γ σ Y z → ∀ (h : ℝ≥0), 0 < h → ∀ y : ℝ,
    (∫ w, falls l (powerIndex α γ) h y σ (Y h w) ∂P) ≤
      bound C p (powerIndex α γ) (2*h) y σ

theorem ordinary_tail {α γ l p : ℝ} (a : RootAux.Admissible α γ)
    (hl : 1 < l) (hl' : l < (2:ℝ)^(powerIndex α γ)) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ OrdinaryTail.{v} α γ l p C := by
  let k := powerIndex α γ
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hb : l/(2:ℝ)^k ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr hl'⟩
  obtain ⟨c,C,hc,hC,bridge⟩ :=
    Dot03Bridge.bridge_descent_original.{v} a.lower a.upper a.power a.sub hb
  obtain ⟨M,hM,H⟩ := Laplace30.polynomial_envelope hc (sub_pos.mpr a.sub) hp
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro Ω m P inst F cp rc Y z σ d b hy h hh y
  have ht : 0 < 2*h := by positivity
  have q := ((bridge (d:=d) (b:=b) (μ:=σ) (u:=z) hy (2*h) ht).2.2.2.2.2 y).2.2
  let A := {w | level k h y (Y h w) < l * level k (2*h) y σ}
  have mY := ((weak_data (d:=d) (b:=b) hy).adapted h).mono (F.le h) le_rfl
  have ma : MeasurableSet A := measurableSet_lt ((level_meas k hh y).comp mY) measurable_const
  have eq : (∫ w, falls l k h y σ (Y h w) ∂P) = P.real A := by
    change (∫ w, A.indicator (fun _ => (1:ℝ)) w ∂P) = _
    rw [integral_indicator_const _ ma,smul_eq_mul,mul_one]
  rw [eq]
  refine (measureReal_mono (μ:=P) (miss_subset Y σ l k hh y ht)).trans (q.trans ?_)
  have E : HeatStart.evolve σ (2*h : ℝ≥0) y / ((2*h : ℝ≥0):ℝ)^k =
      level k (2*h) y σ := by
    rw [level,Real.rpow_neg (NNReal.coe_nonneg _),div_eq_mul_inv,mul_comm]
  rw [E,TerminalInterval.bound,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (H _ (level_nonneg _ _ _ _)) hC.le

end Unified.AncestorGridTail
end

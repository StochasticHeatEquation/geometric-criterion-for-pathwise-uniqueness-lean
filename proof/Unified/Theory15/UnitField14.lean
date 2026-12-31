import Unified.Theory15.UnitAtom14
import Unified.Theory15.UnitHolder14
import Unified.Theory15.UnitClock14

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}


def scalar (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  decay (s,y) * (wt s y * H s ω y)

def input (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) : V :=
  H s ω y • WAtom s y

def base (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  multiplier z * H z.1.toNNReal ω z.2

def charge (a : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  eLpNorm (decay • base H ω) (ENNReal.ofReal a) unitBox

def two (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) := eLpNorm (base H ω) 2 unitBox

def costC := ENNReal.ofReal (Real.sqrt energyC)

theorem costC_finite : costC ≠ ∞ := ENNReal.ofReal_ne_top

private def weightedField (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  wt s y * H s ω y

private theorem plane_pred (F : Filtration ℝ≥0 m) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    Tail.Pred F (fun s _ y => g (s,y)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => ((p.1.1 : ℝ),p.2)) :=
    (measurable_coe_nnreal_real.comp ht).prodMk measurable_snd
  exact hg.comp hz

private theorem mul_pred {K : ℝ≥0 → Ω → ℝ → ℝ} (p : Tail.Pred F H) (q : Tail.Pred F K) :
    Tail.Pred F (fun s ω y => H s ω y * K s ω y) := by
  unfold Tail.Pred at p q ⊢
  exact Measurable.mul p q

private theorem weighted_pred (hp : Tail.Pred F H) : Tail.Pred F (weightedField H) :=
  mul_pred (plane_pred F multiplier multiplier_meas) hp

private theorem scalar_pred (hp : Tail.Pred F H) : Tail.Pred F (scalar H) := by
  have hd : Measurable decay := by unfold decay; fun_prop
  exact mul_pred (plane_pred F decay hd) (weighted_pred hp)

private theorem pair_meas {E : Type*} [MeasurableSpace E]
    (F : Filtration ℝ≥0 m) (g : ℝ≥0 × ℝ → E) (hg : Measurable g) :
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ => g (p.1.1,p.2)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1.1,p.2)) :=
    ht.prodMk measurable_snd
  exact hg.comp hz

set_option maxHeartbeats 2400000 in
private theorem input_pred (hp : Tail.Pred F H) : Tail.Pred F (input H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) := hp
  have hk : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => WAtom p.1.1 p.2) :=
    pair_meas (E := V) F (Function.uncurry WAtom) WAtom_meas
  exact hm.smul hk

private theorem rearrange (h w c d : ℝ≥0∞) :
    h * (w * (c * d)) = c * (d * (w * h)) := by ac_rfl

set_option maxHeartbeats 800000 in
private theorem input_dom (H : ℝ≥0 → Ω → ℝ → ℝ) :
    Dom 1 costC (input H) (scalar H) := by
  intro s _ hs ω y
  unfold input scalar costC
  rw [eNorm_smul,eNorm_mul,eNorm_mul]
  exact (mul_le_mul_right (WAtom_bound hs y) ‖H s ω y‖ₑ).trans_eq (rearrange _ _ _ _)

theorem inputs (hp : Tail.Pred F H) :
    Tail.Pred F (scalar H) ∧ Tail.Pred F (input H) ∧ Dom 1 costC (input H) (scalar H) :=
  ⟨scalar_pred hp,input_pred hp,input_dom H⟩

theorem scalar_eq (hp : Tail.Pred F H) (ha : 0 < a) (ω : Ω) :
    Tail.clock a 0 1 H ω ^ (1/a:ℝ) =
      eLpNorm (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2) (ENNReal.ofReal a) unitBox := by
  have hm : Measurable (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2) :=
    hp.meas.comp (measurable_const.prodMk measurable_id)
  rw [← Q_box, Q, AfterCut.slab_eq,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal ha.le,
    lintegral_prod _ (hm.eNorm.pow_const a).aemeasurable]
  <;> rfl

private theorem coe_time_ae :
    ∀ᵐ p : ℝ × ℝ ∂unitBox, (p.1.toNNReal : ℝ) = p.1 := by
  rw [← Q_box]
  filter_upwards [ae_restrict_mem (measurable_region 0 1)] with p h
  exact Real.coe_toNNReal _ (by simpa using h.1.1.le)

theorem charge_eq (hp : Tail.Pred F H) (ha : 0 < a) (ω : Ω) :
    Tail.clock a 0 1 (scalar H) ω ^ (1/a:ℝ) = charge a H ω := by
  rw [scalar_eq (scalar_pred hp) ha, charge]
  apply eLpNorm_congr_ae
  filter_upwards [coe_time_ae] with p ht
  change decay ((p.1.toNNReal : ℝ),p.2) *
      (wt (p.1.toNNReal : ℝ) p.2 * H p.1.toNNReal ω p.2) =
    decay p * (wt p.1 p.2 * H p.1.toNNReal ω p.2)
  rw [ht]
  <;> rfl

theorem charge_meas (hp : Tail.Pred F H) (ha : 0 < a) : Measurable (charge a H) := by
  rw [← show (fun ω => Tail.clock a 0 1 (scalar H) ω ^ (1/a:ℝ)) = charge a H from
    funext (charge_eq hp ha)]
  exact ((scalar_pred hp).clock a 0 1).pow_const _

private theorem two_clock (hp : Tail.Pred F H) (ω : Ω) :
    Tail.clock 2 0 1 (weightedField H) ω ^ (1/2:ℝ) = two H ω := by
  rw [scalar_eq (weighted_pred hp) (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat, two]
  apply eLpNorm_congr_ae
  filter_upwards [coe_time_ae] with p ht
  change wt (p.1.toNNReal : ℝ) p.2 * H p.1.toNNReal ω p.2 =
    wt p.1 p.2 * H p.1.toNNReal ω p.2
  rw [ht]

theorem two_meas (hp : Tail.Pred F H) : Measurable (two H) := by
  rw [← show (fun ω => Tail.clock 2 0 1 (weightedField H) ω ^ (1/2:ℝ)) = two H from
    funext (two_clock hp)]
  exact ((weighted_pred hp).clock 2 0 1).pow_const (1/2:ℝ)

theorem ready (hp : Tail.Pred F H) (ha : 0 < a)
    (hf : (∫⁻ ω, charge a H ω ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (input H) ω ≠ ∞ := by
  obtain ⟨hs,_,dom⟩ := inputs hp
  refine finite ha costC_finite dom hs ?_
  simp_rw [charge_eq hp ha]
  exact hf

def compareC (a : ℝ) : ℝ≥0∞ :=
  if h : 1 < a ∧ a ≤ 2 then (compare_two h.1 h.2).choose else 0

theorem compareC_spec (ha : 1 < a) (ha' : a ≤ 2) :
    compareC a ≠ ∞ ∧ ∀ f : ℝ × ℝ → ℝ,
      eLpNorm (decay • f) (ENNReal.ofReal a) unitBox ≤ compareC a * eLpNorm f 2 unitBox := by
  unfold compareC
  rw [dif_pos (show 1 < a ∧ a ≤ 2 from ⟨ha,ha'⟩)]
  exact (compare_two ha ha').choose_spec

theorem charge_le_two (ha : 1 < a) (ha' : a ≤ 2) (G : Set Ω) :
    (∫⁻ ω in G, charge a H ω ∂P) ≤ compareC a * ∫⁻ ω in G, two H ω ∂P := by
  obtain ⟨hc,h⟩ := compareC_spec ha ha'
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_mono fun ω => h (base H ω)


end Unified.Theory15.UnitNoise14

import Unified.Local20.SingleLocal
import Unified.Local20.SingleLimit
import Unified.Local20.SingleGlue

/-! The common localization of the start and the accumulated source
works for every mark band on the original filtered space. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Single
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

open Cap (view)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S : Set ℝ} {M : ℝ}

variable {η : ℝ≥0} {B R δ : ℝ} {b : Ω → Field} {H V : ℝ≥0 → Ω → ℝ → ℝ}
    {κ : Type*} {d : HilbertBasis κ ℝ Conv.Space}
    {L N : ℝ≥0 → Ω → Conv.Space}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)

variable {c : ℝ≥0 → Ω → ℝ → ℝ} {W : Ω → Conv.Space}
variable {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field}

def level (ξ : Ω → FiniteMeasure ℝ) (q : Ω → Field) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if ((ξ ω).mass : ℝ) ≤ (n:ℝ) then (stop q n ω : WithTop ℝ≥0) else 0

def input (ξ : Ω → FiniteMeasure ℝ) (q : Ω → Field) (n : ℕ) :=
  Cap.data (start ξ n) (clip q (stop q n))

theorem level_stop (hξ : Measurable[F 0] ξ) (hq : Cap.Density P F q) (n : ℕ) :
    IsStoppingTime F (level ξ q n) := by
  intro t
  have hm : MeasurableSet[F t] {ω | ((ξ ω).mass : ℝ) ≤ (n:ℝ)} :=
    measurableSet_le ((Clock.measurable_mass.comp hξ).mono (F.mono bot_le) le_rfl)
      measurable_const
  have he : {ω | level ξ q n ω ≤ (t : WithTop ℝ≥0)} =
      {ω | ((ξ ω).mass : ℝ) ≤ (n:ℝ)}ᶜ ∪ {ω | (stop q n ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    by_cases h : ((ξ ω).mass : ℝ) ≤ (n:ℝ) <;> simp [level,h]
    exact WithTop.coe_le_coe.mpr (show (0:ℝ≥0) ≤ t from bot_le)
  rw [he]
  exact hm.compl.union (is_stop hq n t)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem covers (ξ : Ω → FiniteMeasure ℝ) (hq : Cap.Density P F q) :
    Covers P (level ξ q) := by
  filter_upwards [stop_full hq] with ω hw
  obtain ⟨n,hn⟩ := exists_nat_gt ((ξ ω).mass : ℝ)
  filter_upwards [hw,eventually_ge_atTop n] with i hi he
  rw [level,ite_eq_left (hn.le.trans (Nat.cast_le.mpr he)),hi]

theorem input_prefix (η : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (hq : Cap.Density P F q) (n : ℕ) :
    Prefix P (level ξ q n) (base η (Cap.data ξ q)) (base η (input ξ q n)) := by
  refine data_prefix η hq (clip_data hq (is_stop hq n)) ?_ ?_
  · filter_upwards with ω
    intro ht
    by_cases h : ((ξ ω).mass : ℝ) ≤ (n:ℝ)
    · simp [start,h]
    · simp [level,h] at ht
  · filter_upwards with ω
    filter_upwards with y
    intro hy
    have h : level ξ q n ω ≤ (stop q n ω : WithTop ℝ≥0) := by
      unfold level
      split
      · exact le_rfl
      · exact WithTop.coe_le_coe.mpr (show (0:ℝ≥0) ≤ stop q n ω from bot_le)
    exact (indicator_of_mem (show y ∈ {z : Plane | z.1.toNNReal ≤ stop q n ω} from
      WithTop.coe_le_coe.mp (hy.2.trans h)) (q ω)).symm

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem localized_le {τ : Ω → WithTop ℝ≥0} {A B : ℝ≥0 → Ω → ℝ → ℝ}
    (hu : EqualUntil P τ H A) (hv : EqualUntil P τ V B) :
    energy P 0 (stopField τ H - stopField τ V) ≤ energy P 0 (A-B) := by
  apply lintegral_mono_ae
  filter_upwards [hu,hv] with ω h k
  apply lintegral_mono_ae
  filter_upwards [h,k] with y u v
  change ‖w 0 y * (view (stopField τ H) ω y - view (stopField τ V) ω y)‖ₑ ^ 2 ≤
    ‖w 0 y * (view A ω y - view B ω y)‖ₑ ^ 2
  by_cases hz : Cap.Before (τ ω) y <;> simp [stopped,hz,u,v]

include e in
theorem path_unique [Countable κ] (r : Params P F a M B R c S η δ)
    (h : Solution d D M S c W H L) (k : Solution d D M S c W V N) :
    ∀ᵐ ω ∂P, view H ω =ᵐ[slab] view V ω := by
  have hr : Prefix P (fun _ => (1:WithTop ℝ≥0)) (base η W) (base η W) :=
    ae_of_all _ fun _ => ae_of_all _ fun _ _ => rfl
  have hs : IsStoppingTime F (fun _ => (1:WithTop ℝ≥0)) := by
    intro t
    simp
  filter_upwards [before_unique e r hs h k hr] with ω hw
  filter_upwards [hw,inside (u := 1) (by simp)] with y hy ht
  exact hy ht

end Unified.Local20.Single

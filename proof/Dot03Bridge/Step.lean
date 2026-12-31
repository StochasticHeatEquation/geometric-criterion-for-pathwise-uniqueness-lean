import Dot03Bridge.Passage
import Unified.Local18.TailGrid

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Tail Unified.Local18.Backward
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {H : ℝ≥0 → Ω → ℝ} {q w a b C γ : ℝ}

def crossed (H : ℝ≥0 → Ω → ℝ) (b : ℝ) := {ω | down H b ω < 1}

theorem crossed_iff {ω : Ω} : ω ∈ crossed H b ↔ ∃ s : ℝ≥0, s < 1 ∧ H s ω < b := by
  change down H b ω < 1 ↔ _
  rw [down, Function.hittingBtwn_lt_iff (le_refl (1 : ℝ≥0))]
  simp only [mem_Ico, zero_le, true_and, mem_Iio]

theorem down_le (H : ℝ≥0 → Ω → ℝ) (b : ℝ) (ω : Ω) : down H b ω ≤ 1 :=
  Function.hittingBtwn_le _ _ _ _

/-- Exact attainment is needed only before time one. -/
structure Regular (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) (q w : ℝ) : Prop where
  data : Data F P H q
  init : ∀ᵐ ω ∂P, H 0 ω = w
  jump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < 1 →
    Function.leftLim (fun s => H s ω) t ≤ H t ω
  left : ∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] 1) (𝓝 (H 1 ω))

theorem Regular.hit (h : Regular F P H q w) (hb : b ≤ w) :
    IsStoppingTime F (fun ω => (down H b ω : WithTop ℝ≥0)) ∧
    ∀ᵐ ω ∂P, ω ∈ crossed H b → H (down H b ω) ω = b := by
  refine exact_downward_passage b h.data.adapted (.of_forall fun ω t _ =>
    isRightContinuous_iff_continuousWithinAt_Ici.mp (h.data.cadlag ω).isRightContinuous t)
    (h.init.mono fun ω hω => hb.trans_eq hω.symm) ?_
  exact h.jump.mono fun ω hω t ht ht' =>
    ⟨_,(h.data.cadlag ω).tendsto_nhdsLT_leftLim t,hω t ht ht'⟩

theorem Regular.event (h : Regular F P H q w) (b : ℝ) :
    MeasurableSet[F 1] (crossed H b) := by
  by_cases hb : b ≤ w
  · simpa only [crossed, WithTop.coe_lt_coe] using (h.hit hb).1.measurableSet_lt 1
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) MeasurableSet.univ
  apply eventuallyEqSet_iff.2
  filter_upwards [h.init] with ω hω
  exact iff_of_true (crossed_iff.mpr ⟨0,zero_lt_one,hω.trans_lt (lt_of_not_ge hb)⟩) (mem_univ _)

/-- A conditional first-moment estimate after the actual truncated entrance
time. It is derived from the deterministic q-clock in the next module. -/
def AtEntrance (P : Measure Ω) (F : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ)
    (w γ C : ℝ) : Prop :=
  ∀ b ≤ w, ∀ ht : IsStoppingTime F (fun ω => (down H b ω : WithTop ℝ≥0)),
    P[inc H (down H b) | ht.measurableSpace] ≤ᵐ[P] cost H γ C (down H b)

theorem Regular.one_step (h : Regular F P H q w) (tail : AtEntrance P F H w γ C)
    (ha : a ≤ w) (hba : b ≤ a) :
    P.real (crossed H b) * (a-b) ≤ P.real (crossed H a) * (C*(1 + a^γ)) := by
  obtain ⟨ht,hit⟩ := h.hit ha
  have hA : MeasurableSet[ht.measurableSpace] (crossed H a) := by
    simpa only [crossed, WithTop.coe_lt_coe] using ht.measurableSet_lt' 1
  have hAm := ht.measurableSpace_le _ hA
  have hBm := F.le 1 _ (h.event b)
  have sub : crossed H b ⊆ crossed H a := by
    intro ω hw
    obtain ⟨s,hs,hv⟩ := crossed_iff.mp hw
    exact crossed_iff.mpr ⟨s,hs,hv.trans_le hba⟩
  have ii := inc_int h.data ht (down_le H a)
  have low : (∫ _ in crossed H b, a-b ∂P) ≤ ∫ ω in crossed H b, inc H (down H a) ω ∂P := by
    refine integral_mono_ae (integrable_const _) ii.integrableOn ?_
    filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae hit] with ω hw hor
    obtain ⟨s,hs,hv⟩ := crossed_iff.mp hw
    have he := hor (sub hw)
    have st : down H a ω ≤ s := Function.hittingBtwn_le_of_mem
      (f := fun t => H t ω) (t₀ := 0) (t₁ := 1) (A := Iio a) bot_le (hv.trans_le hba)
    have cmp : ‖H s ω - H (down H a ω) ω‖ₑ ≤ maximum (down H a ω) 1 H ω :=
      le_iSup₂_of_le (s:ℝ) ⟨NNReal.coe_le_coe.mpr st,NNReal.coe_le_coe.mpr hs.le⟩ (by simp)
    have aux := ENNReal.toReal_mono (max_fin h.data (down_le H a ω) ω) cmp
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), he] at aux
    exact le_trans (by linarith [neg_le_abs (H s ω - a)] : a-b ≤ |H s ω - a|) aux
  have high : (∫ ω in crossed H a, inc H (down H a) ω ∂P) ≤
      ∫ _ in crossed H a, C*(1 + a^γ) ∂P := by
    rw [← setIntegral_condExp ht.measurableSpace_le ii hA]
    refine integral_mono_ae integrable_condExp.integrableOn (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae hit,
      ae_restrict_of_ae (tail a ha ht)] with ω hw he hb
    simpa only [cost,he hw] using hb
  rw [setIntegral_const,smul_eq_mul] at low high
  exact low.trans ((setIntegral_mono_set ii.integrableOn
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall sub)).trans high)

end Dot03Bridge
#print axioms Dot03Bridge.Regular.one_step

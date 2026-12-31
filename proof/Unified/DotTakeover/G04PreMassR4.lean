import Unified.DotTakeover.G04SourceR2
import Unified.ClockStop

open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Weights
open SourceR2 Recovery

variable {Ω : Type*} {V : Paths.Process Ω}

def past (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈(t:ℝ) * (n+1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

theorem bounds (n : ℕ) {t : ℝ≥0} (h : 0 < t) :
    past n t < t ∧ (t:ℝ) - 1 / (n + 1 : ℝ) ≤ (past n t : ℝ) := by
  have ht : 0 < (t:ℝ) := h
  have hq : 0 < (n:ℝ)+1 := by positivity
  have hp : 1 ≤ ⌈(t:ℝ) * (n + 1)⌉₊ := Nat.ceil_pos.mpr (mul_pos ht hq)
  have a := Nat.le_ceil ((t:ℝ) * (n+1))
  have b := Nat.ceil_lt_add_one (mul_pos ht hq).le
  rw [← NNReal.coe_lt_coe]
  simp only [past,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_one,Nat.cast_sub hp,
    Nat.cast_one]
  constructor
  · rw [div_lt_iff₀ hq]
    linarith
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hq]
    linarith

theorem approach {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => past n t) atTop (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
    Eventually.of_forall fun n => (bounds n ht).1⟩
  have hl : Tendsto (fun n : ℕ => (t:ℝ) - 1 / (n+1:ℝ)) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (bounds n ht).2) (fun n => NNReal.coe_le_coe.mpr (bounds n ht).1.le)

theorem mass_cont : Continuous mass := by
  have eq : mass = fun ν => (ν.mass:ℝ) := by
    funext ν
    rw [mass,Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  rw [eq]
  exact NNReal.continuous_coe.comp FiniteMeasure.continuous_mass

def left (V : Paths.Process Ω) (p : ℝ≥0 × Ω) :=
  liminf (fun n => mass (V (past n p.1) p.2)) atTop

theorem left_eq {ω : Ω} (hc : IsCadlag fun t => V t ω) (s : ℝ) :
    left V (s.toNNReal,ω) = pre V ω s := by
  unfold left pre
  by_cases ht : 0 < s.toNNReal
  · exact ((mass_cont.tendsto _).comp
      ((hc.tendsto_nhdsLT_leftLim _).comp (approach ht))).liminf_eq
  have h0 := le_antisymm (le_of_not_gt ht) (bot_le : (0:ℝ≥0) ≤ _)
  have hbot : 𝓝[<] (0:ℝ≥0) = ⊥ := by simp [nhdsWithin]
  simp only [h0,leftLim_eq_of_eq_bot _ hbot]
  have ez (n : ℕ) : past n 0 = 0 := by simp [past]
  simp [ez]

variable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}

theorem past_pred (hv : Adapted F V) (n : ℕ) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => V (past n p.1) p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun q : ℝ≥0 × Ω => q.1) := SheTheorem.Picard.predictable_time
  have hm : Measurable (past n) :=
    (measurable_of_countable (fun k : ℕ => ((k-1:ℕ):ℝ≥0)/(n+1))).comp
      (measurable_coe_nnreal_real.mul_const ((n:ℝ)+1)).nat_ceil
  intro A hA
  let r (k : ℕ) := (k:ℝ≥0)/(n+1)
  have eq : (fun p : ℝ≥0 × Ω => V (past n p.1) p.2) ⁻¹' A =
      ({(0:ℝ≥0)} ×ˢ (V 0 ⁻¹' A)) ∪
      ⋃ k : ℕ, {q : ℝ≥0 × Ω | past n q.1 = r k} ∩ (Ioi (r k) ×ˢ (V (r k) ⁻¹' A)) := by
    ext ⟨t,ω⟩
    simp only [mem_preimage,mem_union,mem_prod,mem_singleton_iff,mem_iUnion,
      mem_inter_iff,mem_ofPred_eq,mem_Ioi]
    constructor
    · intro h
      by_cases ht : t = 0
      · subst t; exact Or.inl ⟨rfl,by simpa [past] using h⟩
      exact Or.inr ⟨⌈(t:ℝ)*(n+1)⌉₊ - 1,rfl,(bounds n (bot_lt_iff_ne_bot.mpr ht)).1,h⟩
    · rintro (⟨rfl,h⟩|⟨k,e,_,h⟩)
      · simpa [past] using h
      rwa [e]
  rw [eq]
  exact (measurableSet_predictable_singleton_bot_prod (𝓕 := F) (hv 0 hA)).union
    (MeasurableSet.iUnion fun k => (measurableSet_eq_fun (hm.comp ht) measurable_const).inter
      (measurableSet_predictable_Ioi_prod (𝓕 := F) (hv (r k) hA)))

theorem left_pred (hv : Adapted F V) : Measurable[F.predictable] (left V) :=
  Measurable.liminf (fun n => (show Measurable mass from by
    have eq : mass = fun ν => (ν.mass:ℝ) := by
      funext ν
      rw [mass,Measure.real_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
    rw [eq]
    exact Clock.measurable_mass).comp (past_pred hv n))

def H (h : Test) (V : Paths.Process Ω) (q : (ℝ≥0 × Ω) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (h (left V q.1) q.1.1 q.2)

theorem H_pred {h : Test} (hv : Adapted F V) (hh : Good h) :
    Measurable[F.predictable.prod inferInstance] (H h V) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1:ℝ)) :=
    measurable_coe_nnreal_real.comp SheTheorem.Picard.predictable_time
  exact (hh.1.comp (((left_pred hv).comp measurable_fst).prodMk
    ((ht.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal

omit m in
theorem H_eq {h : Test} {ω : Ω} (hc : IsCadlag (fun t => V t ω)) (s : ℝ≥0) (y : ℝ) :
    H h V ((s,ω),y) = ENNReal.ofReal (eval h V ω s y) := by
  have eq := left_eq hc (s:ℝ)
  rw [Real.toNNReal_coe] at eq
  simp only [H,eval,eq]

end G04.Dual.Weights

import Unified.BridgeMax
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpOrder

noncomputable section
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 m) {X : Ω → ℝ}

def Peak {μ : Measure Ω} (F : Filtration ℝ≥0 m) (S : Finset ℝ≥0) (X R : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ R ω) ∧ (∀ t ∈ S, ∀ ω, |μ[X | F t] ω| ≤ R ω) ∧
    (∀ ω b, 0 ≤ b → (∀ t ∈ S, |μ[X | F t] ω| ≤ b) → R ω ≤ b)

/-- Order the observation times and charge each increase in the running maximum
to the terminal variable by pulling the increase out of conditional expectation. -/
theorem peak_energy (hX : MemLp X 2 μ) (S : Finset ℝ≥0) :
    ∃ R : Ω → ℝ, Peak (μ := μ) F S X R ∧ MemLp R 2 μ ∧
      (∀ t, (∀ u ∈ S, u ≤ t) → StronglyMeasurable[F t] R) ∧
      (∫ ω, R ω ^ 2 ∂μ) ≤ 2 * ∫ ω, R ω * |X ω| ∂μ := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨0, ?_, MemLp.zero, fun _ _ => stronglyMeasurable_const, ?_⟩
    · simp [Peak]
    · simp
  | insert t S hlt ih =>
    obtain ⟨R,⟨h0,hb,hmin⟩,hR,hme,hE⟩ := ih
    let Y := μ[X | F t]
    let A : Ω → ℝ := fun ω => max (R ω) |Y ω|
    have hY : MemLp Y 2 μ := hX.condExp (by norm_num)
    have hA : MemLp A 2 μ := hR.sup hY.abs
    have hr := hme t (fun u hu => (hlt u hu).le)
    have hy : StronglyMeasurable[F t] Y := stronglyMeasurable_condExp
    have ha : StronglyMeasurable[F t] A := by
      let : MeasurableSpace Ω := F t
      exact hr.sup hy.norm
    refine ⟨A, ?_, hA, fun v hv => ha.mono (F.mono (hv t (Finset.mem_insert_self _ _))), ?_⟩
    · refine ⟨fun ω => (h0 ω).trans (le_max_left _ _), ?_, ?_⟩
      · intro u hu ω
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_max_right _ _
        · exact (hb u hu ω).trans (le_max_left _ _)
      · intro ω b h hn
        exact max_le (hmin ω b h (fun u hu => hn u (Finset.mem_insert_of_mem hu)))
          (hn t (Finset.mem_insert_self _ _))
    let B : Ω → ℝ := fun ω => A ω - R ω
    have hB : MemLp B 2 μ := hA.sub hR
    have hm : StronglyMeasurable[F t] B := ha.sub hr
    have hBX : Integrable (B * |X|) μ := hB.integrable_mul hX.abs
    have hcond : (∫ ω, B ω * |Y ω| ∂μ) ≤ ∫ ω, B ω * |X ω| ∂μ := by
      have hj : ∀ᵐ ω ∂μ, |Y ω| ≤ μ[|X| | F t] ω := by
        change (fun ω => |μ[X | F t] ω|) ≤ᵐ[μ] μ[fun ω => |X ω| | F t]
        simpa only [Real.norm_eq_abs] using
          (norm_condExp_le (μ := μ) (m := F t) X)
      have hout := condExp_mul_of_stronglyMeasurable_left hm hBX
        (hX.abs.integrable (by norm_num))
      calc
        _ ≤ ∫ ω, μ[B * |X| | F t] ω ∂μ := by
          apply integral_mono_ae (hB.integrable_mul hY.abs) integrable_condExp
          filter_upwards [hj,hout] with ω hw he
          rw [he]
          exact mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (le_max_left _ _))
        _ = _ := integral_condExp (F.le t)
    have hstep : (∫ ω, A ω ^ 2 ∂μ) ≤
        ∫ ω, R ω ^ 2 + 2 * (B ω * |Y ω|) ∂μ := by
      apply integral_mono hA.integrable_sq
        (hR.integrable_sq.add ((hB.integrable_mul hY.abs).const_mul 2))
      intro ω
      change A ω ^ 2 ≤ R ω ^ 2 + 2 * ((A ω - R ω) * |Y ω|)
      unfold A
      rcases le_total (R ω) |Y ω| with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg (R ω - |Y ω|)]
      · rw [max_eq_left h]; simp
    have hby : Integrable (fun ω => B ω * |Y ω|) μ := hB.integrable_mul hY.abs
    rw [integral_add hR.integrable_sq (hby.const_mul 2),
      integral_const_mul] at hstep
    have hs : (∫ ω, B ω * |X ω| ∂μ) =
        (∫ ω, A ω * |X ω| ∂μ) - ∫ ω, R ω * |X ω| ∂μ := by
      simp only [B, sub_mul]
      exact integral_sub (hA.integrable_mul hX.abs) (hR.integrable_mul hX.abs)
    linarith

theorem peak_square (hX : MemLp X 2 μ) (S : Finset ℝ≥0) :
    ∃ R : Ω → ℝ, Peak (μ := μ) F S X R ∧ MemLp R 2 μ ∧
      (∫ ω, R ω ^ 2 ∂μ) ≤ 4 * ∫ ω, X ω ^ 2 ∂μ := by
  obtain ⟨R,h,hR,_,he⟩ := peak_energy F hX S
  refine ⟨R,h,hR,?_⟩
  have hh : (∫ ω, 4 * (R ω * |X ω|) ∂μ) ≤
      ∫ ω, R ω ^ 2 + 4 * (X ω ^ 2) ∂μ := by
    apply integral_mono ((hR.integrable_mul hX.abs).const_mul 4)
      (hR.integrable_sq.add (hX.integrable_sq.const_mul 4))
    intro ω
    change 4 * (R ω * |X ω|) ≤ R ω ^ 2 + 4 * X ω ^ 2
    nlinarith [sq_nonneg (R ω - 2 * |X ω|), sq_abs (X ω)]
  rw [integral_add hR.integrable_sq (hX.integrable_sq.const_mul 4),
    integral_const_mul, integral_const_mul] at hh
  linarith

#print axioms peak_square
theorem doob_grid (hX : MemLp X 2 μ) (q : ℕ → ℝ≥0) :
    ∃ E : Ω → ℝ, Integrable E μ ∧ (∀ ω, 0 ≤ E ω) ∧
      (∀ᵐ ω ∂μ, ∀ n, μ[X | F (q n)] ω ^ 2 ≤ E ω) ∧
      (∫ ω, E ω ∂μ) ≤ 4 * ∫ ω, X ω ^ 2 ∂μ := by
  let S := fun n => (Finset.range (n+1)).image q
  choose R hp hr he using fun n => peak_square F hX (S n)
  let G := fun n ω => ENNReal.ofReal (R n ω ^ 2)
  have hm (n) : AEMeasurable (G n) μ :=
    ((hr n).integrable_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have mono : Monotone G := by
    intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ ((hp i).1 ω) _ 2
    apply (hp i).2.2 ω _ ((hp j).1 ω)
    exact fun t ht => (hp j).2.1 t (Finset.image_mono q
      (Finset.range_mono (Nat.succ_le_succ hij)) ht) ω
  let U := fun ω => ⨆ n, G n ω
  have hu : AEMeasurable U μ := AEMeasurable.iSup hm
  have hi : (∫⁻ ω, U ω ∂μ) ≤ ENNReal.ofReal (4 * ∫ ω, X ω ^ 2 ∂μ) := by
    unfold U
    rw [lintegral_iSup' hm (ae_of_all _ fun ω _ _ hij => mono hij ω)]
    refine iSup_le fun n => ?_
    have eq := ofReal_integral_eq_lintegral_ofReal (hr n).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)
    exact eq.ge.trans (ENNReal.ofReal_le_ofReal (he n))
  have hf := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hae := ae_lt_top' hu hf
  refine ⟨fun ω => (U ω).toReal, integrable_toReal_of_lintegral_ne_top hu hf,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [hae] with ω hw
    intro n
    have h := (hp n).2.1 (q n) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_self n))) ω
    have hk := ENNReal.toReal_mono hw.ne (le_iSup (fun k => G k ω) n)
    simp only [G, ENNReal.toReal_ofReal (sq_nonneg _)] at hk
    exact (sq_abs _).ge.trans ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans hk)
  · rw [integral_toReal hu hae]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg
      (fun _ => sq_nonneg _)))] at hh

open Unified.Stable

theorem marked_maximal {α : Index} (D : MarkedPRM α μ F)
    {g : Ω × Point → ℝ} (h : MarkedPredictable F g)
    (hf : MemLp g 2 (μ.prod (intensity α))) {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω)) (he : ∀ t, M t =ᵐ[μ] D.process h hf t)
    (T : ℝ≥0) :
    ∃ E : Ω → ℝ, Integrable E μ ∧ (∀ ω, 0 ≤ E ω) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω ^ 2 ≤ E ω) ∧
      (∫ ω, E ω ∂μ) ≤ 4 * ∫ p, g p ^ 2 ∂μ.prod (intensity α) := by
  let q := fun n => min (denseSeq ℝ≥0 n) T
  obtain ⟨E,hE,h0,hq,hb⟩ := doob_grid F (Lp.memLp (D.predictableIntegral h hf)) q
  rw [D.predictable_isometry h hf] at hb
  refine ⟨E,hE,h0,?_,hb⟩
  filter_upwards [hc,hq,ae_all_iff.mpr (fun n => he (q n))] with ω hw hd hh
  intro t ht
  by_contra! hgt
  have hx : ∀ᶠ u in 𝓝[>] t, E ω < M u ω ^ 2 :=
    ((hw.isRightContinuous t).pow 2).eventually (lt_mem_nhds hgt)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr)
  have heq : E ω < M (q n) ω ^ 2 := by
    rcases ht.eq_or_lt with e|e
    · rw [show q n = t from (min_eq_right (e ▸ hn.le : T ≤ denseSeq ℝ≥0 n)).trans e.symm]
      exact hgt
    · exact hr' ⟨lt_min hn e, (min_le_left _ _).trans_lt hn'⟩
  rw [hh n] at heq
  exact heq.not_ge (hd n)

#print axioms marked_maximal

theorem stopped_maximal {α : Index} (D : MarkedPRM α μ F)
    {g : Ω × Point → ℝ} (h : MarkedPredictable F g)
    (hf : MemLp g 2 (μ.prod (intensity α))) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) {M : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω))
    (he : ∀ t, M t =ᵐ[μ] D.process (h.stopped hτ) (stopped_memLp hτ hf) t)
    (T : ℝ≥0) :
    ∃ E : Ω → ℝ, Integrable E μ ∧ (∀ ω, 0 ≤ E ω) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, M t ω ^ 2 ≤ E ω) ∧
      (∫ ω, E ω ∂μ) ≤ 4 * ∫ p in untilSet τ, g p ^ 2 ∂μ.prod (intensity α) := by
  obtain ⟨E,hE,h0,hq,hb⟩ := marked_maximal F D (h.stopped hτ) (stopped_memLp hτ hf) hc he T
  refine ⟨E,hE,h0,hq,?_⟩
  rw [← integral_indicator (untilMeas hτ)]
  refine hb.trans (le_of_eq (congrArg (fun r : ℝ => 4 * r) (integral_congr_ae ?_)))
  filter_upwards with p
  by_cases hp : p ∈ untilSet τ <;> simp [stopped,hp]

#print axioms stopped_maximal

end Unified.Theory11

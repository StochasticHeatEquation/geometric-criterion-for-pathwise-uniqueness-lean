import Unified.Theory12.ReadFubini

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

theorem reads_closed_event {D : Ω → Prop} {X : ℕ → Ω → ℝ} {R : Ω → ℝ}
    {H : ℕ → ℝ × Ω × ℝ → ℝ} {G : ℝ × Ω × ℝ → ℝ}
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (R ω)))
    (hi : MemLp G 2 (planeNoise P))
    (hl : Tendsto (fun n => ∫ z, (H n z - G z)^2 ∂planeNoise P) atTop (𝓝 0))
    (h : ∀ n, ∃ Y, Reads W Y (H n) ∧ ∀ᵐ ω ∂P, D ω → X n ω = Y ω) :
    ∃ Y, Reads W Y G ∧ ∀ᵐ ω ∂P, D ω → R ω = Y ω := by
  choose Y hY heY using h
  have hy' := hY
  choose A hA hB using hY
  have ha : Tendsto (fun n => (A n).val) atTop (𝓝 (hi.toLp G)) := by
    apply tendsto_sq_norm
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [lp_square]
    apply integral_congr_ae
    filter_upwards [hB n,hi.coeFn_toLp,Lp.coeFn_sub (A n).val (hi.toLp G)] with z hz hg he
    simp only [he,Pi.sub_apply,hz,hg]
  let B : (elementarySubspace P F).topologicalClosure :=
    ⟨hi.toLp G,isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n => (A n).property)⟩
  have hb : Reads W (closureIntegral W B) G := ⟨B,EventuallyEq.rfl,hi.coeFn_toLp.symm⟩
  have hm : TendstoInMeasure P Y atTop (closureIntegral W B) := by
    exact reads_limit (c := fun _ => 0) (d := 0) tendsto_const_nhds
      (by simpa using hy') (by simpa using hb) hl
  obtain ⟨s,hs,he⟩ := hm.exists_seq_tendsto_ae
  refine ⟨_,hb,?_⟩
  filter_upwards [hr,he,ae_all_iff.mpr heY] with ω hw hw' hx
  intro hd
  exact tendsto_nhds_unique ((hw.comp hs.tendsto_atTop).congr'
    (Eventually.of_forall fun n => hx (s n) hd)) hw'

theorem reads_closed_tail {D : Ω → Prop} {X : ℕ → Ω → ℝ} {R : Ω → ℝ}
    {H : ℕ → ℝ × Ω × ℝ → ℝ} {G : ℝ × Ω × ℝ → ℝ}
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (R ω)))
    (hi : MemLp G 2 (planeNoise P))
    (hl : Tendsto (fun n => ∫ z, (H n z - G z)^2 ∂planeNoise P) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ Y, Reads W Y (H n) ∧ ∀ᵐ ω ∂P, D ω → X n ω = Y ω) :
    ∃ Y, Reads W Y G ∧ ∀ᵐ ω ∂P, D ω → R ω = Y ω := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hs := tendsto_add_atTop_nat k
  exact reads_closed_event (X := fun n => X (n+k)) (H := fun n => H (n+k))
    (hr.mono fun _ hw => hw.comp hs) hi (hl.comp hs) (fun n => hk _ (Nat.le_add_left k n))

end Unified.Theory12

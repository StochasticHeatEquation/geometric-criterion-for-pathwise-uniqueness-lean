import DotBias6.QCut
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem approx_both (c : QCamp D Q R T) (hg : MarkedPredictable F g) :
    ∃ u, Approx a F g u ∧ ∀ n, SimpleWindow a F (weighted R (u n)) := by
  let f := trunc (exhaustion a) Nat.cast g
  have hf : Approx a F g f := canonical hg a
  let u := fun (n : ℕ) (z : Ω × Point) => if tiltB R z ≤ n then f n z else 0
  have hd (n z) : |u n z| ≤ |f n z| := by
    unfold u
    split <;> simp
  have hu (n) : SimpleWindow a F (u n) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    refine sw_dom (hf.finite n) ?_ (hd n)
    exact Measurable.ite (measurableSet_le c.pred measurable_const)
      (hf.finite n).pred measurable_const
  refine ⟨u,⟨hu,fun n z => (hd n z).trans (hf.dom n z),?_⟩,?_⟩
  · intro z
    refine (hf.lim z).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (tiltB R z))]
      with n hn
    exact (if_pos hn).symm
  · intro n
    obtain ⟨B,hB⟩ := (hu n).bounded
    obtain ⟨W,hW⟩ := (hu n).support
    refine ⟨c.pred_w (hu n).pred,⟨(1+n:ℝ)*max B 0,?_⟩,⟨W,fun z hz => by
      simp [weighted,hW z hz]⟩⟩
    intro z
    by_cases hz : tiltB R z ≤ n
    · rw [weighted,norm_mul,Real.norm_of_nonneg (add_nonneg zero_le_one (c.nonneg _))]
      exact mul_le_mul (by linarith) ((hB z).trans (le_max_left ..))
        (norm_nonneg _) (by positivity)
    · simp only [weighted,u,if_neg hz,mul_zero,norm_zero]
      positivity

theorem approx_local (c : QCamp D Q R T) (hg : MarkedPredictable F g)
    (hz : ∀ z, z.2.1 ≤ 0 → g z = 0) (v : ℝ≥0) (hl : 0 < l) :
    ∃ u, Approx a F g u ∧ ∀ n, QWindow a F R v
      (byTime v (fun z => u n z / l)) := by
  obtain ⟨u,hu,hw⟩ := approx_both c hg
  have hb (f : Ω × Point → ℝ) (h : SimpleWindow a F f) :
      SimpleWindow a F (byTime v (fun z => f z / l)) := by
    obtain ⟨B,hB⟩ := h.bounded
    obtain ⟨W,hW⟩ := h.support
    have hp : MarkedPredictable F (fun z => f z/l) := Measurable.div h.pred measurable_const
    have hs : SimpleWindow a F (fun z => f z/l) := by
      refine ⟨hp,⟨B/l,?_⟩,⟨W,fun z hz => by simp [hW z hz]⟩⟩
      intro z
      rw [norm_div,Real.norm_of_nonneg hl.le]
      exact div_le_div_of_nonneg_right (hB z) hl.le
    refine sw_dom hs (byTime_pred v hp) ?_
    intro z
    unfold byTime
    split <;> simp
  refine ⟨u,hu,fun n => ⟨hb _ (hu.finite n),?_,?_,?_⟩⟩
  · have he : weighted R (byTime v (fun z => u n z / l)) =
        byTime v (fun z => weighted R (u n) z / l) := by
      ext z
      by_cases h : z.2.1 ≤ v <;> simp [byTime,h,weighted,mul_div_assoc]
    rw [he]
    exact hb _ (hw n)
  · intro z h
    simp [byTime,h.not_ge]
  · intro z h
    have h0 : u n z = 0 := by simpa [hz z h] using hu.dom n z
    simp [byTime,h0]

#print axioms approx_local
end DotBias6

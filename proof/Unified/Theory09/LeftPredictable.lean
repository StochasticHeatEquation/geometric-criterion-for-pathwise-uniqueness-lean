import Unified.Theory09.StoppedBand

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open TopologicalSpace

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
/-- A predictable version valid simultaneously for all strictly positive
times. Encoding with exp lets us use the measurable extended-real limsup. -/
theorem predict_left_exp {Y : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ≥0 → ℝ}
    (ha : Adapted F Y)
    (hlft : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 (Z ω t))) :
    ∃ H : ℝ≥0 × Ω → ℝ, Measurable[F.predictable] H ∧
      (∀ p, 0 ≤ H p) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        H (t,ω) = Real.exp (-Z ω t) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let A (q : ℝ≥0) (z : ℝ≥0 × Ω) :=
    if q < z.1 then ENNReal.ofReal (Real.exp (-Y q z.2)) else 0
  have hm (q) : Measurable (A q) := by
    apply measurable_of_Ioi
    intro a
    have h := (ha q).neg.exp.ennreal_ofReal
    convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q) (h (measurableSet_Ioi (a := a))) using 1
    ext p
    by_cases hq : q < p.1 <;> simp [A,hq]
  let p (k n : ℕ) (z : ℝ≥0 × Ω) :=
    denseSeq ℝ n ∈ Ioo ((z.1:ℝ) - 1/((k:ℝ)+1)) (z.1:ℝ)
  have hex (k : ℕ) (z : ℝ≥0 × Ω) : ∃ n, p k n z :=
    (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (sub_lt_self _ (by positivity)))
  let r (k : ℕ) (z : ℝ≥0 × Ω) := denseSeq ℝ (Nat.find (hex k z))
  let V (k : ℕ) (z : ℝ≥0 × Ω) := A (r k z).toNNReal z
  have hv (k) : Measurable (V k) := by
    apply Measurable.find (f := fun n => A (denseSeq ℝ n).toNNReal)
      (p := p k) (fun _ => hm _) _ (hex k)
    intro n
    have ht := NNReal.continuous_coe.measurable.comp (SheTheorem.Picard.predictable_time (F := F))
    exact (measurableSet_lt (ht.sub measurable_const) measurable_const).inter
      (measurableSet_lt measurable_const ht)
  refine ⟨_,(Measurable.limsup hv).ennreal_toReal,fun _ => ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hlft] with ω hx t ht
  have hq (k : ℕ) : r k (t,ω) ∈ Ioo ((t:ℝ) - 1/((k:ℝ)+1)) (t:ℝ) := Nat.find_spec (hex k (t,ω))
  have hl : Tendsto (fun k : ℕ => (t:ℝ) - 1/((k:ℝ)+1)) atTop (𝓝 (t:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hr := tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (hq k).1.le) (fun k => (hq k).2.le)
  have hs (k) : (r k (t,ω)).toNNReal < t := by
    simpa using (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.mpr ht)).mpr (hq k).2
  have hn : Tendsto (fun k => (r k (t,ω)).toNNReal) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using (continuous_real_toNNReal.tendsto _).comp hr,
      .of_forall hs⟩
  have he := (ENNReal.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp ((hx t ht).comp hn).neg)
  have hw : Tendsto (fun k => V k (t,ω)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-Z ω t)))) :=
    he.congr' (.of_forall fun k => (ite_eq_left (hs k)).symm)
  rw [hw.limsup_eq,ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem predict_past (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f) :
    ∃ H : ℝ≥0 × Ω → ℝ, Measurable[F.predictable] H ∧
      (∀ p, 0 ≤ H p) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        H (t,ω) = Real.exp (-Gaussian.pair (Function.leftLim (fun s => X s ω) t) f) := by
  refine predict_left_exp (Y := fun t ω => Gaussian.pair (X t ω) f)
    (Z := fun ω t => Gaussian.pair (Function.leftLim (fun s => X s ω) t) f)
    (fun q => (pair_meas hf).comp (S.paths.adapted q)) ?_
  filter_upwards [S.paths.cadlag] with ω hx t _
  exact ((pair_cont hf).tendsto _).comp (hx.tendsto_nhdsLT_leftLim _)

end Unified.Theory09

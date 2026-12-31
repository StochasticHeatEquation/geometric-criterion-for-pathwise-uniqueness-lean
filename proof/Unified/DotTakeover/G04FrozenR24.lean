import Unified.DotTakeover.G04HoldR23
open MeasureTheory Set Filter Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace G04.Dual.Lock

variable {Ω : Type*} {V : Paths.Process Ω} {σ η : Ω → WithTop ℝ≥0} {T : ℝ≥0} {ω : Ω}
    {α γ ε L B : ℝ} {v : Paths.Field Ω} {J : Ω → List Hit} {μ : FiniteMeasure ℝ} {b : Branch}

theorem replace_pre {a m t c M : ℝ} {ρ : Measure ℝ} {p q : ℝ → ℝ} {l : List Hit}
    (h : Trace ρ p c t M a m l) (he : EqOn p q (Ioc a t)) :
    Trace ρ q c t M a m l ∧ ∀ i ∈ l, i.s ∈ Ioc a t := by
  induction h with
  | last ha hp hm =>
    exact ⟨Trace.last ha (fun x hx => (he hx).symm.trans (hp x hx)) hm,by simp⟩
  | @step a m i l ha ht hp tail ih =>
    obtain ⟨tr,hmem⟩ := ih (fun _ h => he ⟨ha.trans h.1,h.2⟩)
    rw [he (show i.s ∈ Ioc a t from ⟨ha,ht⟩)] at tr
    refine ⟨Trace.step ha ht (fun x hx => (he ⟨hx.1,hx.2.trans ht⟩).symm.trans (hp x hx)) tr,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨ha,ht⟩
    exact ⟨ha.trans (hmem j hj).1,(hmem j hj).2⟩

theorem clock (h : IsCadlag (fun s => V s ω)) (g : Test) (α : ℝ) (v : Paths.Field Ω)
    (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) :
    useClock (occ α v σ T ω) (eval g (hold V σ T) ω) = useClock (occ α v σ T ω) (eval g V ω) := by
  apply integral_congr_ae
  filter_upwards [occ_ae ω] with p hp
  exact congrArg (fun z => g z p.1 p.2) (pre_eq h hp)

theorem paid (h : IsCadlag (fun s => V s ω)) (g : Test) (k : ℝ → ℝ)
    (hl : ∀ i ∈ J ω, i.s ∈ Ioc (0:ℝ) (endTime T σ ω : ℝ)) :
    pay (eval g (hold V σ T) ω) k (J ω) = pay (eval g V ω) k (J ω) := by
  unfold pay
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [eval,eval,pre_eq h (hl i hi)]

theorem mild [MeasurableSpace Ω] {P : Measure Ω}
    (h : MildAt P μ V v σ J α b ε T) :
    MildAt P μ (hold V σ T) v σ J α b ε T := by
  intro A hA
  filter_upwards [h A hA] with ω hω
  rw [live le_rfl]
  exact hω

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

theorem stopped [F.IsComplete P] (h : Stopped P F μ V v σ J α γ b ε L B T) :
    Stopped P F μ (hold V σ T) v σ J α γ b ε L B T := by
  have hc : ∀ᵐ ω ∂P, IsCadlag (fun s => hold V σ T s ω) := h.paths.mono fun _ hω => cadlag hω
  have ha := (h.arcs.and h.paths).mono fun ω he =>
    replace_pre he.1 (q:=pre (hold V σ T) ω) (fun _ hx => (pre_eq he.2 hx).symm)
  refine ⟨h.alpha,h.gamma,h.index,h.eps,h.level,h.budget,?_,adapted h.stopping h.adapted h.paths T,
    h.predictable,hc,h.stopping,hc.mono (fun _ hω => pre_meas hω),h.cap,?_,?_,h.marks,?_,?_⟩
  · filter_upwards [h.start] with ω he
    exact (live (show (0:ℝ≥0) ≤ endTime T σ ω from bot_le)).trans he
  · filter_upwards [h.paths,h.below] with ω hp hb x hx
    rw [pre_eq hp hx]
    exact hb x hx
  · filter_upwards [h.hit] with ω he
    rw [live le_rfl]
    exact he
  · filter_upwards [ha] with ω he
    rw [live le_rfl]
    exact he.1
  intro g hg k hk hi
  have he : (fun ω => pay (eval g (hold V σ T) ω) k (J ω)) =ᵐ[P]
      fun ω => pay (eval g V ω) k (J ω) := by
    filter_upwards [h.paths,ha] with ω hp hm
    exact paid hp g k hm.2
  have hu : (fun ω => useClock (occ α v σ T ω) (eval g (hold V σ T) ω)) =ᵐ[P]
      fun ω => useClock (occ α v σ T ω) (eval g V ω) :=
    h.paths.mono fun _ hp => clock hp g α v σ T
  obtain ⟨ha',hb',he'⟩ := h.rate g hg k hk hi
  exact ⟨ha'.congr hu.symm,hb'.congr he.symm,by rw [integral_congr_ae he,integral_congr_ae hu,he']⟩

omit m in
theorem left_measure (h : IsCadlag (fun s => V s ω)) {x : ℝ}
    (hx : x ∈ Ioc (0:ℝ) (endTime T σ ω)) :
    Function.leftLim (fun s => hold V σ T s ω) x.toNNReal =
      Function.leftLim (fun s => V s ω) x.toNNReal := by
  have ht : x.toNNReal ≤ endTime T σ ω := Real.toNNReal_le_iff_le_coe.mpr hx.2
  let : (𝓝[<] x.toNNReal).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr hx.1⟩
  apply leftLim_eq_of_tendsto
  apply (h.tendsto_nhdsLT_leftLim _).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (live ((le_of_lt ha).trans ht)).symm

omit m in
theorem survivor (V : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (A : Set ℝ) :
    survive (hold V σ T) σ T A = survive V σ T A := by
  funext ω
  by_cases h : ω ∈ {ω | (T:WithTop ℝ≥0) < σ ω}
  · rw [survive,survive,indicator_of_mem h,indicator_of_mem h]
    have e : T ≤ endTime T σ ω := (endTime_of_survive h).symm.le
    rw [live e]
  rw [survive,survive,indicator_of_notMem h,indicator_of_notMem h]

/-- Fully stopped output. X remains constant from min(T,σ) onward.
Its left limits, signed compensation formula, terminal trace and
tested mild equation use the original J and stopped field. -/
structure Frozen (P : Measure Ω) (F : Filtration ℝ≥0 m) (f : ℝ → ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) (J : Ω → List Hit)
    (α γ : ℝ) (b : Branch) (ε L B : ℝ) (T : ℝ≥0) : Prop where
  stopped : Stopped P F μ X v σ J α γ b ε L B T
  constant : ∀ ω t, endTime T σ ω ≤ t → X t ω = X (endTime T σ ω) ω
  density : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc 0 (endTime T σ ω : ℝ)),
    (Function.leftLim (fun t => X t ω) s.toNNReal).toMeasure =
      Paths.densityMeasure (v s.toNNReal ω)
  mild : MildAt P μ X v σ J α b ε T
  prob : P.real {ω | σ ω ≤ T} ≤
      (∫ y, f y) / L + (b.symbol 1 1)⁻¹ * Real.exp L / B
  alive : ∀ A, MeasurableSet A → Integrable (survive X σ T A) P ∧
    (∫ ω, survive X σ T A ω ∂P) ≤
      (volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x))).real A
  gap : ∀ q x : ℝ, b.index < q → q < α → 0 ≤ x →
      0 ≤ x ^ b.index - b.symbol ε x ∧
      x ^ b.index - b.symbol ε x ≤ b.gapConst q * ε ^ (q - b.index) * x ^ q

theorem fixed [F.IsRightContinuous] [F.IsComplete P] {f : ℝ → ℝ}
    (h : Outcome P F f μ V v η J α γ b ε L B T)
    (he : heat μ T = volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x))) :
    let σ := first η T α v B
    Frozen P F f μ (hold V σ T) v σ J α γ b ε L B T := by
  refine ⟨stopped h.raw.stopped,?_,?_,mild h.mild,h.exit,?_,h.gap⟩
  · intro ω t ht
    rw [held ht,live le_rfl]
  · filter_upwards [h.raw.paths,h.raw.density] with ω hc hd
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with s hs ht
    rw [left_measure hc ht]
    exact hs
  intro A hA
  rw [survivor,← he]
  exact h.alive A hA

end G04.Dual.Lock

namespace G04.Dual
open Unified.Theory01.PowerHeat

theorem cutoff_dual_clock_stopped {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    ∃ (b : Branch), b.index = α * γ ∧ 0 < b.symbol 1 1 ∧
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m), F.IsComplete P ∧ F.IsRightContinuous ∧
    ∃ (D : Driving P F b) (μ : FiniteMeasure ℝ),
      μ.toMeasure = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      mass μ = (∫ y, f y) ∧
      (∀ T : ℝ≥0, heat μ T = volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x))) ∧
      ∀ ε : ℝ, 0 < ε ∧ ε ≤ 1 →
      ∃ W : Iterate.Family, GlobalLaw α (b.drift ε) W ∧
      ∀ (L B : ℝ) (T : ℝ≥0), 1 + (∫ y, f y) < L → 0 < B →
      ∃ (V : Paths.Process Ω) (v : Paths.Field Ω) (η : Ω → WithTop ℝ≥0) (J : Ω → List Hit),
        EvolutionOn P F μ W α ε L B T V v η J b D ∧
        Outcome P F f μ V v η J α γ b ε L B T ∧
        let σ := first η T α v B
        Lock.Frozen P F f μ (Lock.hold V σ T) v σ J α γ b ε L B T := by
  obtain ⟨b,hb,hpos,E,m,P,hP,F,hco,hrc,D,μ,hμ,hm,he,law⟩ :=
    cutoff_dual_clock ha hγ f hf hs hc
  refine ⟨b,hb,hpos,E,m,P,hP,F,hco,hrc,D,μ,hμ,hm,he,?_⟩
  intro ε hε
  obtain ⟨W,hw,go⟩ := law ε hε
  refine ⟨W,hw,?_⟩
  intro L B T hL hB
  obtain ⟨V,v,η,J,hv,ho⟩ := go L B T hL hB
  exact ⟨V,v,η,J,hv,ho,Lock.fixed ho (he T)⟩

end G04.Dual

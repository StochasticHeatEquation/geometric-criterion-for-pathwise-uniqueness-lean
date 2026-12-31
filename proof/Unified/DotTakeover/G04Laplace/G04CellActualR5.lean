import Unified.DotTakeover.G04Laplace.G04CellExpectR4
open MeasureTheory Set Filter Unified Unified.Stable Unified.Local16 SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Weights
open ArcTest SourceR2 Iterate Progress Recovery

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {V : Paths.Process Ω} {v : Paths.Field Ω} {η : Ω → WithTop ℝ≥0} {J : Ω → List Hit}
    {α γ ε L B : ℝ} {T s t : ℝ≥0} {W : Iterate.Family} {μ : Iterate.Space}
    {b : Branch} {A : Set Ω} {f₀ : ℝ → ℝ}

/-- Both actual cutoff branches. The conditional event is in the original
dual filtration at the cell start; no added generator or independence
hypothesis is introduced. The endpoint is heat transported from the actual
stopped value, including a crossing jump. -/
theorem stopped_cell_expectation (D : Driving P F b)
    (hw : GlobalLaw α (b.drift ε) W)
    (hE : EvolutionOn P F μ W α ε L B T V v η J b D)
    (ho : Outcome P F f₀ μ V v η J α γ b ε L B T)
    (hst : s ≤ t) (htT : t ≤ T) (hA : MeasurableSet[F s] A)
    (hAlive : ∀ ω ∈ A, (s:WithTop ℝ≥0) < first η T α v B ω)
    (R : ℝ) (hR : (t:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    let σ := first η T α v B
    (∫⁻ ω, cellEndpoint V σ T t A R f ω ∂P) =
      (∫⁻ ω,cellEndpoint V σ T s A R f ω ∂P) +
      (∫⁻ ω,occCell α v σ T (cellSymbol b ε V s t A R f) ω ∂P) := by
  dsimp only
  have hr := ho.raw.stopped
  have hal : ∀ᵐ ω ∂P, ω ∈ A → s ≤ endTime T (first η T α v B) ω := by
    refine ae_of_all P fun ω hω => ?_
    rw [← WithTop.coe_le_coe,coe_end,le_min_iff,WithTop.coe_le_coe]
    exact ⟨hst.trans htT,(hAlive ω hω).le⟩
  refine stopped_cell_expectation_core (μ:=μ) (J:=J) hw hr.eps.1 hr.adapted hr.paths hr.predictable
    hr.stopping hr.cap ?_ hst hA hal R hR f hf ?_
  · cases b with
    | linear =>
      change V = (fun t _ => ArcTest.flow W μ t) ∧
        v = (fun t _ y => if t ≤ NoJump.edge W μ α B T then (W μ t y).toNNReal else 0) ∧
        η = (fun _ => ⊤) ∧ J = (fun _ => []) at hE
      rcases hE with ⟨rfl,rfl,rfl,rfl⟩
      refine ae_of_all P fun ω => ?_
      have he : endTime T (first (fun _ => ⊤) T α
          (fun t (_:Ω) y => if t ≤ NoJump.edge W μ α B T then (W μ t y).toNNReal else 0) B) ω =
          endTime T (cap T α (NoJump.density W μ α B T) B) () := by
        change endTime T (cap T α
          (fun t (_:Ω) y => if t ≤ NoJump.edge W μ α B T then (W μ t y).toNNReal else 0) B) ω = _
        rw [cap_eq,cap_eq]
        rfl
      rw [he]
      exact NoJump.interlaced_realized hw (zero_lt_one.trans hr.alpha.1) B T
    | stable j =>
      let a : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
      change V = a.path D ∧ v = a.killed D ∧ η = a.massTime D ∧ J = a.jumps D ∧ _ at hE
      rcases hE with ⟨rfl,rfl,rfl,rfl,hl,hpair,hex⟩
      have hb : a.good := ⟨zero_lt_one.trans hr.alpha.1,hr.eps.1,hw.joint⟩
      have hL : mass μ < L := by linarith [hr.level]
      exact a.interlaced_realized D hw hb hL
  · cases b with
    | linear =>
      change V = (fun t _ => ArcTest.flow W μ t) ∧
        v = (fun t _ y => if t ≤ NoJump.edge W μ α B T then (W μ t y).toNNReal else 0) ∧
        η = (fun _ => ⊤) ∧ J = (fun _ => []) at hE
      rcases hE with ⟨rfl,rfl,rfl,rfl⟩
      simp [generalPay,occCell,cellComp,Branch.rate]
    | stable j =>
      let a : Iterate.Data := ⟨W,α,ε,L,B,T,μ⟩
      change V = a.path D ∧ v = a.killed D ∧ η = a.massTime D ∧ J = a.jumps D ∧ _ at hE
      rcases hE with ⟨rfl,rfl,rfl,rfl,hl,hpair,hex⟩
      have hpay := (actual_generalPay D (zero_lt_one.trans hr.alpha.1) hr.eps.1
        hr.predictable hr.stopping (cellMark_pred (t:=t) hr.adapted hA R f) hl).2
      have he : (fun ω => ∫⁻ p, markReadGeneral j ε (cellMark (a.path D) s t A R f) ω p
          ∂occ α (a.killed D) (first (a.massTime D) T α (a.killed D) B) T ω) =
          occCell α (a.killed D) (first (a.massTime D) T α (a.killed D) B) T
            (cellComp (.stable j) ε (a.path D) s t A R f) := by
        funext ω
        exact lintegral_congr (cellMark_read j ε (a.path D) s t A R f ω)
      exact hpay.trans (congrArg (fun z => ∫⁻ ω, z ω ∂P) he)

end G04.Dual.Weights
#print axioms G04.Dual.Weights.stopped_cell_expectation

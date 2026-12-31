import Unified.ResolveDynamics

/-! One-time laws for random starts with bounded mass. The filtered spaces,
noise observations and bounds on the two sides may differ. -/
open MeasureTheory Set Filter Real SheTheorem
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified
open Resolve Shift Stable

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    [F.IsComplete P] [G.IsComplete Q] [F.IsRightContinuous] [G.IsRightContinuous]
    {ξ : Ω → State} {η : Δ → State} {X : Paths.Process Ω} {Y : Paths.Process Δ}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {p : Parameters} {L M : ℕ} {γ : ℝ} {b : Index}

theorem Resolve.Evolution.equal (h : Evolution p P F ξ X u) (k : Evolution p Q G η Y v)
    (hL : Bounded ξ P L) (hM : Bounded η Q M) (h0 : P.map ξ = Q.map η)
    (t : ℝ≥0) : P.map (X t) = Q.map (Y t) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    exact (Measure.map_congr h.paths.initial).trans
      (h0.trans (Measure.map_congr k.paths.initial).symm)
  refine marginal_ext_real h.paths k.paths ?_ t ht
  intro f hf hi T hT r hr
  let g : Probe := ⟨f,hf,hi⟩
  let U : ℝ≥0 := ⟨T,hT.le⟩
  have hu : 0 < U := hT
  have hp := h.uniform_moments hL
  have hq := k.uniform_moments hM
  have hq2 := p.hqa.le.trans p.ha'
  have hq1 := p.hj.trans p.hjq.le
  have hP := h.tilt.generator h.paths h.fixed p.ha p.ha' p.hj p.hjq.le hq2 hp hu hr
  have hQ := k.tilt.generator k.paths k.fixed p.ha p.ha' p.hj p.hjq.le hq2 hq hu hr
  rw [h0] at hP
  obtain ⟨C,hC,hc⟩ := hp U hu
  obtain ⟨D,hD,hd⟩ := hq U hu
  have : IsProbabilityMeasure (P.map (X U)) :=
    ⟨by rw [Measure.map_apply ((h.paths.adapted U).mono (F.le U) le_rfl) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map (Y U)) :=
    ⟨by rw [Measure.map_apply ((k.paths.adapted U).mono (G.le U) le_rfl) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hcmp := hP.compare hQ (occupation_envelope h.paths h.fixed hr.le hq1 hC hc)
    (occupation_envelope k.paths k.fixed hr.le hq1 hD hd) p.ha p.ha' p.hj p.hjq hq2 hr
    (exp_pos _).le g
  have h1 := (occupation_integral h.paths (T:=U) (r:=r) g.measurable (g.integrable _)).1
  have h2 := (occupation_integral k.paths (T:=U) (r:=r) g.measurable (g.integrable _)).1
  rw [occupation_result h.paths,occupation_result k.paths,← integral_sub h1 h2] at hcmp
  simp_rw [marginal_eq h.paths hf,marginal_eq k.paths hf,mul_sub]
  exact hcmp

theorem Shift.WhiteStart.equal_marginal {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (h : WhiteStart W γ ξ X u) (k : WhiteStart V γ η Y v)
    (hL : Bounded ξ P L) (hM : Bounded η Q M) (h0 : P.map ξ = Q.map η)
    (t : ℝ≥0) : P.map (X t) = Q.map (Y t) :=
  (white_evolution h).equal (white_evolution k) hL hM h0 t

theorem Shift.JumpStart.equal_marginal {D : MarkedPRM b P F} {N : MarkedPRM b Q G}
    (h : JumpStart D γ ξ X u) (k : JumpStart N γ η Y v)
    (hL : Bounded ξ P L) (hM : Bounded η Q M) (h0 : P.map ξ = Q.map η)
    (t : ℝ≥0) : P.map (X t) = Q.map (Y t) :=
  (jump_evolution h).equal (jump_evolution k) hL hM h0 t

end Unified
#print axioms Unified.Resolve.Evolution.equal
#print axioms Unified.Shift.WhiteStart.equal_marginal
#print axioms Unified.Shift.JumpStart.equal_marginal

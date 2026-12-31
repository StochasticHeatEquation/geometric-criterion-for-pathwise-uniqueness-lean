import Group12Main.WeakSurvival
import Unified.ResolveEqual
/- The accepted marginal comparison uses only these four clauses
   once the uniform moments have been established. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Branching
universe v w
variable {Ω : Type v} {Δ : Type w} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {μ ν δ : FM}
    {u : Paths.Field Ω} {v : Paths.Field Δ} {p : Parameters} {a j q γ : ℝ} {i : Option Stable.Index}

structure LaplaceData (p : Parameters) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : FM) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  paths : RandomPaths P F p.a (fun _ => μ) X u
  fixed : Fixed X P
  tilt : TiltEquation P F X u p.a p.j
  moments : UniformMoments P u p.q

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem laplace_data [F.IsComplete P] [F.IsRightContinuous]
    (h : Evolution p P F (fun _ => μ) X u) : LaplaceData p P F μ X u := by
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass : ℝ)
  exact ⟨h.paths,h.fixed,h.tilt,h.uniform_moments (L := L) (.of_forall fun _ => hL.le)⟩

theorem equal_marginal (h : LaplaceData p P F μ X u) (k : LaplaceData p Q G μ Y v)
    
    (t : ℝ≥0) : P.map (X t) = Q.map (Y t) := by
  have h0 : P.map (fun _ => μ) = Q.map (fun _ => μ) := by
    rw [Measure.map_const,Measure.map_const,measure_univ,measure_univ]
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    exact (Measure.map_congr h.paths.initial).trans
      (h0.trans (Measure.map_congr k.paths.initial).symm)
  refine marginal_ext_real h.paths k.paths ?_ t ht
  intro f hf hi T hT r hr
  let g : Probe := ⟨f,hf,hi⟩
  let U : ℝ≥0 := ⟨T,hT.le⟩
  have hu : 0 < U := hT
  have hp := h.moments
  have hq := k.moments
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
    (Real.exp_pos _).le g
  have h1 := (occupation_integral h.paths (T:=U) (r:=r) g.measurable (g.integrable _)).1
  have h2 := (occupation_integral k.paths (T:=U) (r:=r) g.measurable (g.integrable _)).1
  rw [occupation_result h.paths,occupation_result k.paths,← integral_sub h1 h2] at hcmp
  simp_rw [marginal_eq h.paths hf,marginal_eq k.paths hf,mul_sub]
  exact hcmp


end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.equal_marginal

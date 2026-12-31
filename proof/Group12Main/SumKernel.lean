import Group12Main.SumTilt
/- The branching relation for the actual physical kernel follows
   from the marginal comparison on the independent product. -/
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


def parameters (i : Option Stable.Index) {γ : ℝ} (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    Parameters :=
  match i with
  | none => Resolve.white γ hg
  | some a => Resolve.jump a γ hg

theorem parameters_j (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    (parameters i hg).j = orderedAlpha i * γ := by cases i <;> rfl

theorem weak_dynamics [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (nz : μ ≠ 0) (weak : orderedWeak i γ P F μ X) :
    ∃ u, Evolution (parameters i hg) P F (fun _ => μ) X u := by
  cases i with
  | none =>
    obtain ⟨W,y,hy⟩ := weak
    exact ⟨y,white_evolution (white_start_iff.mp ((gaussian_iff nz).mpr hy)).2⟩
  | some e =>
    obtain ⟨D,y,hy⟩ := weak
    exact ⟨y,jump_evolution (jump_start_iff.mp ((stable_iff nz).mpr hy)).2⟩

def addState (z : FM × FM) : FM := z.1 + z.2

theorem measurable_addState : Measurable addState :=
  measurable_fm_sum measurable_fst measurable_snd

theorem realize (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (nz : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (X : Paths.Process Ω) (u : Paths.Field Ω),
      Evolution (parameters i hg) P F (fun _ => μ) X u ∧
      ∀ t, Measurable (X t) ∧ P.map (X t) = orderedKernel.{0} i hg t μ := by
  let w := Theory09.ordered_power_weak_family hg 0 μ nz
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  have h := w.upper
  rw [zero_add] at h
  obtain ⟨x,he⟩ := weak_dynamics hg nz h
  exact ⟨w.Ω,w.m,w.P,w.pr,w.F,w.ic,w.rc,w.X,x,he,ordered_weak_law hg nz h⟩

theorem convolution (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hj : orderedAlpha i * γ = 1) (t : ℝ≥0) (μ ν : FM) :
    let K := orderedKernel.{0} i hg
    ((K t μ).prod (K t ν)).map addState = K t (μ+ν) := by
  let K := orderedKernel.{0} i hg
  have law := ordered_actual.{0} hg
  have zero := (actual_states law).2.2
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states law).1
  change ((K t μ).prod (K t ν)).map addState = K t (μ+ν)
  by_cases m0 : μ = 0
  · rw [m0,zero_add,zero,Measure.dirac_prod,
      Measure.map_map measurable_addState measurable_prodMk_left]
    simp only [Function.comp_def,addState,zero_add]
    exact Measure.map_id
  by_cases n0 : ν = 0
  · rw [n0,add_zero,zero,Measure.prod_dirac,
      Measure.map_map measurable_addState measurable_prodMk_right]
    simp only [Function.comp_def,addState,add_zero]
    exact Measure.map_id
  obtain ⟨Ω,m,P,pr,F,fc,fr,X,u,hx,lx⟩ := realize hg m0
  obtain ⟨Δ,n,Q,qr,G,gc,gr,Y,v,hy,ly⟩ := realize hg n0
  obtain ⟨Λ,o,R,rr,H,hc,hr,Z,w,hz,lz⟩ := realize hg (Increment.sum_positive n0 μ)
  have d := sum_data ((parameters_j hg).trans hj) hx hy
  have eq := equal_marginal d (laplace_data hz) t
  have mx := (lx t).1
  have my := (ly t).1
  unfold K
  rw [← (lx t).2,← (ly t).2,← (lz t).2,Measure.map_prod_map _ _ mx my,
    Measure.map_map measurable_addState (mx.prodMap my)]
  exact eq

theorem actual_convolution {K : Unified.Local17.Physical.Law}
    (h : actualLaw.{0} K a γ) (hj : a * γ = 1) (t : ℝ≥0) (μ ν : FM) :
    ((K t μ).prod (K t ν)).map addState = K t (μ+ν) := by
  rcases h with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact convolution (i := none) hg hj t μ ν
  · exact convolution (i := some e) hg hj t μ ν

end SHEUnified.Group12.Branching
end

#print axioms SHEUnified.Group12.Branching.realize
#print axioms SHEUnified.Group12.Branching.convolution
#print axioms SHEUnified.Group12.Branching.actual_convolution

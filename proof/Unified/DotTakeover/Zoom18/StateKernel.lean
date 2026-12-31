import Unified.DotTakeover.Zoom18.OrdinaryImports

/-! Candidate for power-state-kernel-proof. No continuity claim is bundled
    with the algebraic and measurable conclusions in this file. -/
open MeasureTheory ProbabilityTheory Set SheTheorem Unified
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group11.Power
open Unified.Local17.Physical
open Unified.Theory15

universe v
local notation "FM" => FiniteMeasure ℝ
variable {γ : ℝ} {a : Stable.Index}

/-- The input c is allowed to vary, as is the initial measure. -/
theorem full_joint {K : Law} [∀ t, IsMarkovKernel (K t)] (hk : jointLaw K) (k : ℝ) :
    Measurable (fun p : ℝ × FM => full K k p.1 p.2) := by
  let R : Kernel (ℝ × FM) FM :=
    ⟨fun p => K (1 - p.1).toNNReal p.2,
      hk.comp (((measurable_const.sub measurable_fst).real_toNNReal).prodMk measurable_snd)⟩
  let _ : IsMarkovKernel R := ⟨fun p => inferInstanceAs
    (IsProbabilityMeasure (K (1-p.1).toNNReal p.2))⟩
  let g := fun p : (ℝ × FM) × FM => focus p.1.1 k 0 p.2
  have mg : Measurable g :=
    (scale_meas k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have e : (fun p : ℝ × FM => full K k p.1 p.2 A) =
      fun p => R p (Prod.mk p ⁻¹' (g ⁻¹' A)) := by
    funext p
    rw [full, Kernel.map_apply _ (focus_meas _ _ _), Measure.map_apply (focus_meas _ _ _) hA]
    rfl
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ := R) (mg hA)

theorem full_markov {K : Law} [∀ t, IsMarkovKernel (K t)] (k c : ℝ) :
    IsMarkovKernel (full K k c) := by
  refine ⟨fun μ => ?_⟩
  rw [full, Kernel.map_apply _ (focus_meas _ _ _)]
  exact (Measure.isProbabilityMeasure_map_iff (focus_meas _ _ _).aemeasurable).mpr inferInstance

def Covariant (K : Law) (k : ℝ) : Prop :=
  ∀ s t x : ℝ, 0 < s → 0 ≤ t → ∀ μ : FM,
    (K t.toNNReal μ).map (focus s k x) = K (t/s).toNNReal (focus s k x μ)

/-- Unrestricted physical lags. In particular s=1 gives translations. -/
theorem white_covariant (hg : 1/2 ≤ γ ∧ γ < 1) :
    Covariant (Shift.whiteKernel.{0} hg) (powerIndex 2 γ) := by
  intro s t x hs ht μ
  by_cases ne : μ = 0
  · have hz := (white_actual_states.{0} hg).2.2
    rw [ne, focus_zero, hz, hz, Measure.map_dirac' (focus_meas _ _ _), focus_zero]
  obtain ⟨S,m,H,p,A,r,c,U,Z,f,h⟩ := white_exists_all.{0} hg μ ne
  obtain ⟨S',m',H',p',A',r',c',U',Z',f',d⟩ :=
    white_exists_all.{0} hg _ (Local17.Rescale.focusNonzero hs (powerIndex 2 γ) x ne)
  have e := Local17.Rescale.whiteScaling hs h d (t/s).toNNReal
  rw [Real.coe_toNNReal _ (div_nonneg ht hs.le), mul_div_cancel₀ _ hs.ne',
    Shift.white_from_state (Shift.white_start_iff.mp h).2,
    Shift.white_from_state (Shift.white_start_iff.mp d).2] at e
  exact e

theorem jump_covariant (hg : 1/a.val ≤ γ ∧ γ < 1) :
    Covariant (Shift.jumpKernel.{0} (b:=a) hg) (powerIndex a.val γ) := by
  intro s t x hs ht μ
  by_cases ne : μ = 0
  · have hz := (jump_actual_states.{0} (a:=a) hg).2.2
    rw [ne, focus_zero, hz, hz, Measure.map_dirac' (focus_meas _ _ _), focus_zero]
  obtain ⟨S,m,H,p,A,r,c,U,Z,f,h⟩ := jump_exists_all.{0} (a:=a) hg μ ne
  obtain ⟨S',m',H',p',A',r',c',U',Z',f',d⟩ :=
    jump_exists_all.{0} (a:=a) hg _ (Local17.Rescale.focusNonzero hs (powerIndex a.val γ) x ne)
  have e := Local17.Rescale.jumpScaling hs h d (t/s).toNNReal
  rw [Real.coe_toNNReal _ (div_nonneg ht hs.le), mul_div_cancel₀ _ hs.ne',
    Shift.jump_from_state (Shift.jump_start_iff.mp h).2,
    Shift.jump_from_state (Shift.jump_start_iff.mp d).2] at e
  exact e

structure KernelFacts (K : Law) (k : ℝ) : Prop where
  markov : ∀ t, IsMarkovKernel (K t)
  initial : ∀ μ, K 0 μ = Measure.dirac μ
  absorbing : ∀ t, K t 0 = Measure.dirac 0
  chapman : ∀ t s, K s ∘ₖ K t = K (t+s)
  joint : jointLaw K
  covariance : Covariant K k
  zoom_prob : ∀ c, IsMarkovKernel (full K k c)
  zoom_joint : Measurable (fun p : ℝ × FM => full K k p.1 p.2)
  zoom_comp : scaleLaw K k
  zoom_one : ∀ μ, full K k 1 μ = Measure.dirac μ

theorem assemble {K : Law} {α k : ℝ}
    (states : ∀ μ, atStart.{0} K α μ) (hz : ∀ t, K t 0 = Measure.dirac 0)
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s)) (z : Covariant K k) :
    KernelFacts K k := by
  have sc : scaling K k := fun s t x hs ht _ => z s t x hs ht
  obtain ⟨hm,hi,hc,hj,_⟩ := state_interface states ck sc
  letI : ∀ t, IsMarkovKernel (K t) := hm
  refine ⟨hm,hi,hz,hc,hj,z,full_markov k,full_joint hj k,scale_law sc hc,?_⟩
  intro μ
  rw [full, Kernel.map_apply _ (focus_meas _ _ _), sub_self, Real.toNNReal_zero, hi,
    Measure.map_dirac' (focus_meas _ _ _), focus_one]

theorem white_kernel (hg : 1/2 ≤ γ ∧ γ < 1) :
    KernelFacts (Shift.whiteKernel.{0} hg) (powerIndex 2 γ) := by
  obtain ⟨st,_,hz⟩ := white_actual_states.{0} hg
  refine assemble st hz ?_ (white_covariant hg)
  intro μ t s
  obtain ⟨S,m,P,p,F,c,r,W,X,u,h⟩ := white_full.{0} hg μ
  exact Shift.white_chapman h t s

theorem jump_kernel (hg : 1/a.val ≤ γ ∧ γ < 1) :
    KernelFacts (Shift.jumpKernel.{0} (b:=a) hg) (powerIndex a.val γ) := by
  obtain ⟨st,_,hz⟩ := jump_actual_states.{0} (a:=a) hg
  refine assemble st hz ?_ (jump_covariant (a:=a) hg)
  intro μ t s
  obtain ⟨S,m,P,p,F,c,r,W,X,u,h⟩ := jump_full.{0} (b:=a) hg μ
  exact Shift.jump_chapman h t s

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {W : WhiteNoise P F} {D : Stable.MarkedPRM a P F}

/-- The same Type 0 kernel works in every original filtration and universe,
including at delay zero. Transition is the past-event identity at every finite stop. -/
theorem white_original (h : Gaussian.WeakSolution W γ μ X u) :
    (∀ t, Shift.Transition P F X t (Shift.whiteKernel.{0} h.admissible t)) ∧
    P.map (trajectory X) = ((whiteLaw h.admissible).law μ).map forgetCad := by
  have hs := Theory02.WhiteTerminal.whiteStart h (SHEClosed.Actual.Regularity.gaussian_paths h)
  constructor
  · intro t
    rw [white_universe.{0,v} h.admissible]
    exact hs.state_transition t
  · have g := white_trajectory hs
    rw [white_universe.{v,0} h.admissible] at g
    exact g.unique ((whiteLaw h.admissible).origin μ)

theorem jump_original (h : Stable.LocalWeakSolution D γ μ X u) :
    (∀ t, Shift.Transition P F X t (Shift.jumpKernel.{0} (b:=a) h.admissible t)) ∧
    P.map (trajectory X) = ((jumpLaw (b:=a) h.admissible).law μ).map forgetCad := by
  have hs := Theory01.JumpTerminal.start h (SHEClosed.Actual.Regularity.stable_paths h)
  constructor
  · intro t
    rw [jump_universe.{0,v} (b:=a) h.admissible]
    exact hs.state_transition t
  · have g := jump_trajectory hs
    rw [jump_universe.{v,0} (b:=a) h.admissible] at g
    exact g.unique ((jumpLaw (b:=a) h.admissible).origin μ)

end SHEUnified.Group11.Power

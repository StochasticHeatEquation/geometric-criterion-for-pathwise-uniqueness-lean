import Unified.DotTakeover.NG.Uncut
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

def move (ρ : FiniteMeasure ℝ) (y b : ℝ) : FiniteMeasure ℝ :=
  ⟨(ρ : Measure ℝ) + ENNReal.ofReal b • Measure.dirac y,
    ⟨by rw [add_apply,smul_apply,Measure.dirac_apply_of_mem (mem_univ y),
        smul_eq_mul,mul_one]
        exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,ENNReal.ofReal_lt_top⟩⟩⟩

def rightSecond (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) :=
  derivWithin (fun b => derivWithin (fun s => V (move ρ y s)) (Ici 0) b) (Ici 0) 0

theorem Test.integrable {f : ℝ → ℝ} (hf : Test f) (ρ : FiniteMeasure ℝ) :
    Integrable f (ρ : Measure ℝ) := by
  obtain ⟨hc,A,_,ha⟩ := hf
  exact Integrable.of_bound hc.continuous.aestronglyMeasurable A
    (Eventually.of_forall fun y => (ha y).1)

theorem origin_move {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    (ρ : FiniteMeasure ℝ) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    origin (move ρ y b) f = origin ρ f + b • atomVector f y := by
  funext i
  have hi : Integrable (f i) (ENNReal.ofReal b • Measure.dirac y) :=
    (integrable_dirac (f := f i) (a := y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ u, f i u ∂((ρ : Measure ℝ) + ENNReal.ofReal b • Measure.dirac y)) = _
  rw [integral_add_measure ((hf i).integrable ρ) hi,integral_smul_measure,
    integral_dirac,ENNReal.toReal_ofReal hb]
  rfl

theorem rightSecond_eq {d : ℕ} {f : Fin d → ℝ → ℝ} (hf : ∀ i, Test (f i))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    rightSecond (fun ν => φ (origin ν f)) ρ y =
      fderiv ℝ (fderiv ℝ φ) (origin ρ f) (atomVector f y) (atomVector f y) := by
  let x := origin ρ f
  let v := atomVector f y
  let g := fun s => φ (origin (move ρ y s) f)
  let dg := fun s : ℝ => fderiv ℝ φ (x+s • v) v
  have he (s) (hs : s ∈ Ici (0:ℝ)) : g s = φ (x+s • v) :=
    congrArg φ (origin_move hf ρ y hs)
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : derivWithin g (Ici 0) s = dg s := by
    have hu : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) s := uniqueDiffOn_Ici 0 s hs
    exact ((along (hφ.differentiable (by decide)) x v s).hasDerivWithinAt.congr
      he (he s hs)).derivWithin hu
  have hd' : HasDerivAt dg (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
    simpa only [dg,zero_smul,add_zero,map_zero] using
      (along ((first_cont hφ).differentiable one_ne_zero) x v 0).clm_apply (hasDerivAt_const 0 v)
  exact (hd'.hasDerivWithinAt.congr hd (hd 0 (mem_Ici.mpr le_rfl))).derivWithin (uniqueDiffWithinAt_Ici 0)

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {d : ℕ} {f : Fin d → ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

theorem atom_ito (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (hf : ∀ i, Test (f i))
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let V := fun ρ => φ (origin ρ f)
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V
      (fun ρ => fderiv ℝ φ (origin ρ f) (heatVector f ρ)) (rightSecond V) := by
  intro V
  rw [show rightSecond V = _ from funext fun ρ => funext (rightSecond_eq hf hφ ρ)]
  exact uncut_stopped_ito S ha n T t f hf φ hφ

#print axioms atom_ito
end Unified.NG

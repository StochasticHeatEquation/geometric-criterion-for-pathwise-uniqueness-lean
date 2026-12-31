import Unified.Local17.ZoomJumpStart
import Unified.Local17.ZoomTrace

/-! r2354 zoom-rescaled-solution. The process formula and the second
zoom are pointwise in the path. The initial-state identification uses
the same event as the initial condition of the original solution. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
variable {X : Paths.Process Ω} {u : Paths.Field Ω} {ν : FM} {γ : ℝ}

theorem focus_apply (hT : 0 < T) (k x : ℝ) (ν : FM) {A : Set ℝ} (hA : MeasurableSet A) :
    (focus T k x ν : Measure ℝ) A =
      ENNReal.ofReal ((T:ℝ)^(-k-1/2)) * (ν : Measure ℝ) ((fun y => x+Real.sqrt T*y) '' A) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have e : (fun y => (y-x)/Real.sqrt T) ⁻¹' A = (fun y => x+Real.sqrt T*y) '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨(z-x)/Real.sqrt T,hz,by simp only [mul_div_cancel₀ _ hs.ne',add_sub_cancel]⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne'] using hy
  change (ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (ν : Measure ℝ).map (fun y => (y-x)/Real.sqrt T)) A = _
  rw [smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hA,e]

def ZoomIdentities (P : Measure Ω) (ν : FM) (X : Paths.Process Ω) (T : ℝ≥0) (k x : ℝ) : Prop :=
  let Y := process T k x X
  (∀ s w A, MeasurableSet A → (Y s w : Measure ℝ) A =
      ENNReal.ofReal ((T:ℝ)^(-k-1/2)) *
        (X (T*s) w : Measure ℝ) ((fun y => x+Real.sqrt T*y) '' A)) ∧
  (∀ᵐ w ∂P, Y 0 w = focus T k x ν ∧
    focus T k x ν = focus T k x (X ((T:ℝ)-T).toNNReal w)) ∧
  ∀ w (h : ℝ), 0 < h → h ≤ T →
    focus (h/T) k 0 (Y (1-h/T).toNNReal w) = focus h k x (X ((T:ℝ)-h).toNNReal w)

theorem identities (hT : 0 < T) (k x : ℝ) (hi : ∀ᵐ w ∂P, X 0 w = ν) :
    ZoomIdentities P ν X T k x := by
  refine ⟨fun s w _ hA => focus_apply hT k x (X (T*s) w) hA,?_,
    fun w _ hh le => second_zoom hT k x X w hh le⟩
  filter_upwards [hi] with w hw
  simp [process,hw]

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {W : WhiteNoise P F}

theorem stable_rescaled (hT : 0 < T) (x : ℝ) (sol : Stable.LocalWeakSolution D γ ν X u) :
    let k := powerIndex a.val γ
    Stable.LocalWeakSolution (Jump.scaledPRM D hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) ∧
      Paths.PathData P (changed F hT) a.val (focus T k x ν) (process T k x X) (field T k x u) ∧
      ZoomIdentities P ν X T k x :=
  ⟨Jump.local_weak hT x sol,Jump.paths hT _ _ (SHEClosed.Actual.Regularity.stable_paths sol),
    identities hT _ _ sol.paths.initial⟩

theorem stable_solution (hT : 0 < T) (x : ℝ) (sol : Stable.Solution D γ ν X u) :
    let k := powerIndex a.val γ
    Stable.Solution (Jump.scaledPRM D hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) ∧ ZoomIdentities P ν X T k x :=
  ⟨(Jump.solution hT x sol.toLocal).toSolution,identities hT _ _ sol.paths.initial⟩

theorem white_rescaled (hT : 0 < T) (x : ℝ) (sol : Gaussian.WeakSolution W γ ν X u) :
    let k := powerIndex 2 γ
    Gaussian.WeakSolution (noise W hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) ∧
      Paths.PathData P (changed F hT) 2 (focus T k x ν) (process T k x X) (field T k x u) ∧
      ZoomIdentities P ν X T k x :=
  ⟨white_weak hT x sol,transformed_paths hT _ _ (SHEClosed.Actual.Regularity.gaussian_paths sol),
    identities hT _ _ sol.paths.initial⟩

theorem gaussian_solution (hT : 0 < T) (x : ℝ) (sol : Gaussian.Solution W γ ν X u) :
    let k := powerIndex 2 γ
    Gaussian.Solution (noise W hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) ∧ ZoomIdentities P ν X T k x :=
  ⟨white_solution hT x sol,identities hT _ _ sol.paths.initial⟩

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.focus_apply
#print axioms Unified.Local17.Zoom.focus_apply
#check Unified.Local17.Zoom.ZoomIdentities
#print axioms Unified.Local17.Zoom.ZoomIdentities
#check Unified.Local17.Zoom.identities
#print axioms Unified.Local17.Zoom.identities
#check Unified.Local17.Zoom.stable_rescaled
#print axioms Unified.Local17.Zoom.stable_rescaled
#check Unified.Local17.Zoom.stable_solution
#print axioms Unified.Local17.Zoom.stable_solution
#check Unified.Local17.Zoom.white_rescaled
#print axioms Unified.Local17.Zoom.white_rescaled
#check Unified.Local17.Zoom.gaussian_solution
#print axioms Unified.Local17.Zoom.gaussian_solution

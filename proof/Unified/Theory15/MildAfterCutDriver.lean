import Unified.Theory15.MildAfterCutDual
import Unified.Theory15.MildAfterCutStart
import Unified.Theory15.MildAfterCutKernel

/- Both branches use the actual Hilbert stochastic integral over (r,T].
   The white normalization is part of Tail.Walsh. In the marked branch
   univ retains every mark of the original measure. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
namespace Unified.Theory15.AfterCut
open Local16.ClockRoot

variable {r T v : ℝ≥0}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u b : Paths.Field Ω} {μ : FiniteMeasure ℝ} {a γ : ℝ}
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

def Driven (d : Driver P F a) (r T : ℝ≥0) (b : Paths.Field Ω)
    (M : ℝ≥0 → Ω → E r T) : Prop :=
  match d with
  | .white W => ∃ (hp : Tail.Pred F (H r T b))
      (hf : ∀ᵐ ω ∂P, Tail.clock 2 r T (H r T b) ω ≠ ∞),
      Tail.Walsh W (basis r T) hp hf M
  | .marked D => Tail.Jump (basis r T) D (H r T b) r T univ M

variable {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a} {M : ℝ≥0 → Ω → E r T}

theorem exists_driven (q : d.Equation c γ μ X u) (r T : ℝ≥0) :
    ∃ M, Driven d r T (amplitude c γ u) M := by
  cases d with
  | white W =>
    change WhiteEquation W c γ μ X u at q
    have hp := pred (amplitude_pred c γ q.choose.predictable) r T
    have hf := clock (by norm_num) r (Conv.RootPath.gaussian_clock q T)
    obtain ⟨M,j⟩ := Tail.walsh_exists (basis r T) W hp hf
    exact ⟨M,hp,hf,j⟩
  | @marked δ D =>
    change MarkedEquation D c γ μ X u at q
    exact Tail.jump_exists (basis r T) D (pred (amplitude_pred c γ q.choose.predictable) r T)
      MeasurableSet.univ (clock (zero_lt_one.trans δ.property.1) r (Conv.RootPath.stable_clock q T))

theorem white_pair {c : Scheme 2} (q : WhiteEquation W c γ μ X u)
    (j : Driven (.white W) r T (amplitude c γ u) M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
      inner ℝ (observe r T G) (start r T (X r ω) + M T ω) := by
  obtain ⟨J,op,hJ⟩ := (Gaussian.root_input W q).operator T
  obtain ⟨hg,hd⟩ := duality op q.choose r G
  obtain ⟨_,_,hu⟩ := hJ _ hg
  unfold Driven at j
  obtain ⟨_,_,hj⟩ := j
  have hs := hj.scalarize (observe r T G)
  rw [scalar] at hs
  obtain ⟨_,_,he⟩ := hs
  filter_upwards [he,hd,hu] with ω hw hx hu'
  rw [inner_add_right,start_pair,hw T,hx,hu']

theorem marked_pair {c : Scheme δ.val} (q : MarkedEquation D c γ μ X u)
    (j : Driven (.marked D) r T (amplitude c γ u) M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
      inner ℝ (observe r T G) (start r T (X r ω) + M T ω) := by
  obtain ⟨J,op,hJ⟩ := (Stable.root_input q).operator T
  obtain ⟨hg,hd⟩ := duality op q.choose r G
  obtain ⟨I,hi,hu⟩ := hJ _ hg
  change Tail.Jump (basis r T) D (H r T (amplitude c γ u)) r T univ M at j
  have hj := Tail.Jump.scalarize j (pred (amplitude_pred c γ q.choose.predictable) r T)
    MeasurableSet.univ (clock (zero_lt_one.trans δ.property.1) r (Conv.RootPath.stable_clock q T))
      (observe r T G)
  rw [scalar_marked] at hj
  filter_upwards [hd,hu,hi.unique hj] with ω hw hu' he
  rw [hw,hu',he T,inner_add_right,start_pair]

theorem driven_pair (q : d.Equation c γ μ X u)
    (j : Driven d r T (amplitude c γ u) M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (r:ℝ) T, G.observe u ω s) =
      inner ℝ (observe r T G) (start r T (X r ω) + M T ω) := by
  cases d with
  | white W => exact white_pair (W:=W) (c:=c) q j G
  | @marked δ D => exact marked_pair (D:=D) (c:=c) q j G

end Unified.Theory15.AfterCut

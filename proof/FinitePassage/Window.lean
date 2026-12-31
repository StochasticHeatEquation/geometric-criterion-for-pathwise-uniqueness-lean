import DotPhysicalPRM
import DotFinite
import DotPositivePlane

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 Group17.StableArray
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

def onWindow {T : ℕ} (g : Test) (z : QT T) : ℝ := g (z.val.1.toNNReal,z.val.2)

theorem onWindow_good {T : ℕ} {g : Test} (hg : Good g) :
    Measurable (onWindow (T:=T) g) ∧ Bornology.IsBounded (range (onWindow (T:=T) g)) := by
  constructor
  · exact hg.1.comp ((measurable_real_toNNReal.comp
      (measurable_fst.comp measurable_subtype_coe)).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  obtain ⟨M,hM⟩ := hg.2
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨M,?_⟩
  rintro _ ⟨w,rfl⟩
  exact hM _

theorem zero_onWindow {T : ℕ} {g : Test} (ht : Within T g) :
    zeroTest (onWindow (T:=T) g) = g := by
  funext z
  by_cases h : z.1 ∈ Ioo 0 (T:ℝ≥0)
  · have he : ((z.1:ℝ),z.2) ∈ QT T := by
      exact ⟨by simpa only [mem_Ioo,← NNReal.coe_lt_coe,NNReal.coe_zero,NNReal.coe_natCast]
        using h,mem_univ _⟩
    have hx := zeroTest_inside (onWindow (T:=T) g) ⟨_,he⟩
    simpa only [onWindow,Real.toNNReal_coe] using hx
  exact (zeroTest_outside _ z h).trans (ht z h).symm

/-- L11 supplies the full triple on the open Q_T. This conversion keeps
all coefficients in its continuous array encoding, including the count channel. -/
theorem approx_of_window {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn : ∀ n, Ωn n → Y} {A : Ω → Y} {J K : ∀ n, Test → Ωn n → ℝ}
    {e : Y → ArrayR} (he : Continuous e)
    (agree : ∀ n, ∀ g, Good g → J n g =ᵐ[Pn n] K n g)
    (law : ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (range g) →
      TendstoInDistribution (fun n ω => ((X n ω,Yn n ω),J n (zeroTest g) ω))
        atTop (fun ω => ((Z ω,A ω),H T (zeroTest g) ω)) Pn P) :
    ApproxLaw Pn P X Z (fun n => e ∘ Yn n) (e ∘ A) K H := by
  intro T ht g hg hs
  obtain ⟨hm,hb⟩ := onWindow_good (T:=T) hg
  have h := law T ht (onWindow g) hm hb
  rw [zero_onWindow (T:=T) (g:=g) hs] at h
  have hc : Continuous (fun p : (Space × Y) × ℝ => ((p.1.1,e p.1.2),p.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (he.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  refine (h.continuous_comp hc).congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [agree n g hg] with ω hω
  exact Prod.ext rfl hω

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.onWindow
#print axioms SHEClosed.Actual.Passage.onWindow
#check @SHEClosed.Actual.Passage.onWindow_good
#print axioms SHEClosed.Actual.Passage.onWindow_good
#check @SHEClosed.Actual.Passage.zero_onWindow
#print axioms SHEClosed.Actual.Passage.zero_onWindow
#check @SHEClosed.Actual.Passage.approx_of_window
#print axioms SHEClosed.Actual.Passage.approx_of_window

import Unified.DotTakeover.EarlyWindowStrongMarked
import Unified.DotTakeover.EarlyWindowKernelFinal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time terminal H)
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw IsKernel)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

def restrictFiltration {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) : Filtration Time m :=
  ⟨fun t => F t.val.toNNReal,fun _ _ h => F.mono (Real.toNNReal_mono h),fun _ => F.le _⟩

def restrictPath {Ω : Type*} (X : Paths.Process Ω) (t : Time) := X t.val.toNNReal

theorem readTime_lag {h u t : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4)
    (ht : t ∈ sampleTimes) {N j : ℕ} (hj : j ≤ N) :
    (readTime h u N (N+1) t).val.toNNReal =
      (readTime h u N j t).val.toNNReal+(dyad j).toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add,Real.coe_toNNReal _ (readTime h u N (N+1) t).property.1,
    Real.coe_toNNReal _ (readTime h u N j t).property.1,Real.coe_toNNReal _ (dyad_pos j).le,
    readTime_val hu huh hh ht,readTime_val hu huh hh ht,
    scale,if_neg (Nat.not_succ_le_self N),scale,if_pos hj]
  ring

theorem restart_read_congr_version {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration Time m} {Y X : Time → Ω → FM}
    (he : ∀ᵐ w ∂P, ∀ t, Y t w = X t w)
    {R : ℕ → FM → ℝ} {h u k c C : ℝ} {N : ℕ}
    (hr : RestartReadIdentity P F X R h u k c C N) :
    RestartReadIdentity P F Y R h u k c C N := by
  intro j hj t ht
  have hleft : (fun w => R j (Y (readTime h u N j t) w)) =ᵐ[P] (fun w => R j (X (readTime h u N j t) w)) :=
    he.mono fun w hw => congrArg (R j) (hw _)
  have hright : (fun w => barPsi u k c C (X (readTime h u N (N+1) t) w)) =ᵐ[P]
      (fun w => barPsi u k c C (Y (readTime h u N (N+1) t) w)) :=
    he.mono fun w hw => congrArg (barPsi u k c C) (hw _).symm
  exact hleft.trans ((hr j hj t ht).trans (condExp_congr_ae hright))

theorem white_restart_reads {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed 2) (ha : RootAux.Admissible 2 γ)
    {W : WhiteNoise P F} {X : Paths.Process Ω} {u' : Paths.Field Ω} {μ : FM}
    (sol : WhitePath W b.scheme γ μ X u')
    (Q : FM → ProbabilityMeasure (Joint WhiteData))
    (huQ : ∀ ν R, WhiteLaw.{0} b.regular γ ν R → R = Q ν)
    {h u k c C : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4) (N : ℕ) :
    RestartReadIdentity P (restrictFiltration F) (restrictPath X)
      (fun j ν => ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q ν))) h u k c C N := by
  intro j hj t ht
  let r := (readTime h u N j t).val.toNNReal
  let v := (dyad j).toNNReal
  have htime : (readTime h u N (N+1) t).val.toNNReal = r+v :=
    readTime_lag hu huh hh ht hj
  change (fun w => ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q (X r w)))) =ᵐ[P]
      P[(fun w => barPsi u k c C (X (readTime h u N (N+1) t).val.toNNReal w)) | F r]
  rw [htime]
  exact white_conditional_ordinary_window b ha sol Q huQ hu k c C r v

theorem marked_restart_reads (δ : Stable.Index) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} (b : Fixed δ.val) (ha : RootAux.Admissible δ.val γ)
    {D : Stable.MarkedPRM δ P F} {X : Paths.Process Ω} {u' : Paths.Field Ω} {μ : FM}
    (sol : MarkedPath D b.scheme γ μ X u')
    (Q : FM → ProbabilityMeasure (Joint MarkedData))
    (huQ : ∀ ν R, MarkedLaw.{0} (α:=δ) b.regular γ ν R → R = Q ν)
    {h u k c C : ℝ} (hu : 0 < u) (huh : u ≤ h) (hh : h ≤ 1/4) (N : ℕ) :
    RestartReadIdentity P (restrictFiltration F) (restrictPath X)
      (fun j ν => ordinaryRealAverage u k c C (ClosedWindow.terminal (dyad j).toNNReal (Q ν))) h u k c C N := by
  intro j hj t ht
  let r := (readTime h u N j t).val.toNNReal
  let v := (dyad j).toNNReal
  have htime : (readTime h u N (N+1) t).val.toNNReal = r+v :=
    readTime_lag hu huh hh ht hj
  change (fun w => ordinaryRealAverage u k c C (ClosedWindow.terminal v (Q (X r w)))) =ᵐ[P]
      P[(fun w => barPsi u k c C (X (readTime h u N (N+1) t).val.toNNReal w)) | F r]
  rw [htime]
  exact marked_conditional_ordinary_window δ b ha sol Q huQ hu k c C r v

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.white_restart_reads
#print axioms Unified.DotTakeover.EarlyWindow.marked_restart_reads
#print axioms Unified.DotTakeover.EarlyWindow.restart_read_congr_version

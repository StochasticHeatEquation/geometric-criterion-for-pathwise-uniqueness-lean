import L14Increment.Adaptive

/-! On every finite horizon, conditional Laplace tests of the random
image of N agree with tests of N. This is an identity in the original
filtration, including for past events outside the natural filtration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}

namespace Shuffle
variable (S : Shuffle a F) (D : MarkedPRM a P F)

def unchanged (a : Index) (F : Filtration ℝ≥0 m) : Shuffle a F where
  f _ := id
  time _ _ := rfl
  law _ := MeasurePreserving.id _
  pred g hg := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have time : Measurable (fun p : ℝ≥0 × Ω => p.1) := by
      apply measurable_of_Ioi
      intro x
      simpa [Set.prod_univ] using
        (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := x) MeasurableSet.univ)
    exact hg.comp ((time.comp measurable_fst).prodMk measurable_snd)
  outside := ⟨⟨∅,MeasurableSet.empty,by simp⟩,fun _ _ _ => rfl⟩

@[simp] theorem unchanged_measure (ω : Ω) : (unchanged a F).measure D ω = D.N ω :=
  Measure.map_id

def correction (a : Index) (g : Point → ℝ) (t : ℝ≥0) :=
  (∫ z in Laplace.before t, g z ∂intensity a) -
    (∫ z in Laplace.before t, Laplace.psi (g z) ∂intensity a)

def sample (D : MarkedPRM a P F) (S : Shuffle a F) (g : Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ∫ z in Laplace.before t, g z ∂S.measure D ω

theorem normalized {g : Point → ℝ} (mg : Measurable g) (t : ℝ≥0) (ω : Ω) :
    Laplace.density a (fun z => g (S.f z.1 z.2)) (D.value (fun z => g (S.f z.1 z.2))) t ω =
    Real.exp (correction a g t) * Real.exp (-sample D S g t ω) := by
  have mψ : Measurable (fun x => Laplace.psi (g x)) := by unfold Laplace.psi; fun_prop
  have e := (S.law ω).restrict_preimage (Laplace.before_meas t)
  rw [show S.f ω ⁻¹' Laplace.before t = Laplace.before t by
    ext x; simp [Laplace.before,S.time]] at e
  have eq := integral_map e.measurable.aemeasurable
    (mψ.aestronglyMeasurable (μ := ((intensity a).restrict (Laplace.before t)).map (S.f ω)))
  rw [e.map_eq] at eq
  rw [Laplace.density,S.raw_value D mg,raw,Laplace.area,← eq,← Real.exp_add]
  congr 1
  unfold sample correction Laplace.before
  ring

theorem before_zero {g : Point → ℝ} {s : ℝ≥0} (hz : ∀ z : Point, z.1 ≤ s → g z = 0)
    (ω : Ω) :
    Laplace.density a (fun z => g (S.f z.1 z.2)) (D.value (fun z => g (S.f z.1 z.2))) s ω = 1 := by
  have e (N : Measure Point) : (∫ z in Laplace.before s, g (S.f ω z) ∂N) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z h => hz _ ((S.time _ _).le.trans h)
  have h : Laplace.area a (fun z => g (S.f z.1 z.2)) s ω = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z he => ?_
    simp [Laplace.psi,hz (S.f ω z) ((S.time _ _).le.trans he)]
  unfold Laplace.before at e
  rw [Laplace.density,h,MarkedPRM.value,raw]
  dsimp only
  rw [e,e]
  simp

variable [F.IsComplete P]

theorem sample_event {g : Point → ℝ} (mg : Measurable g) {b : ℝ} (hb : ∀ z, ‖g z‖ ≤ b)
    (C : Window a) (hc : ∀ z, z ∉ C.carrier → g z = 0) (hn : ∀ z, 0 ≤ g z)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[F s] B)
    (start : s = 0 ∨ ∀ z : Point, z.1 ≤ s → g z = 0) :
    Real.exp (correction a g t) * (∫ ω in B, Real.exp (-sample D S g t ω) ∂P) =
      P.real B := by
  have h := S.simple mg hb C hc
  have nn (z : Ω × Point) : 0 ≤ g (S.f z.1 z.2) := hn _
  rw [← integral_const_mul]
  simp_rw [← S.normalized D mg]
  rcases start with rfl|hz
  · exact Laplace.finite_mean D h nn t hB
  rw [Laplace.finite_event D h nn hst hB]
  simp_rw [S.before_zero D hz]
  simp [integral_const,measureReal_def]

theorem sample_eq {g : Point → ℝ} (mg : Measurable g) {b : ℝ} (hb : ∀ z, ‖g z‖ ≤ b)
    (C : Window a) (hc : ∀ z, z ∉ C.carrier → g z = 0) (hn : ∀ z, 0 ≤ g z)
    {s t : ℝ≥0} (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[F s] B)
    (start : s = 0 ∨ ∀ z : Point, z.1 ≤ s → g z = 0) :
    (∫ ω in B, Real.exp (-sample D S g t ω) ∂P) =
    ∫ ω in B, Real.exp (-sample D (unchanged a F) g t ω) ∂P :=
  mul_left_cancel₀ (Real.exp_pos _).ne'
    ((S.sample_event D mg hb C hc hn hst hB start).trans
      ((unchanged a F).sample_event D mg hb C hc hn hst hB start).symm)

end Shuffle

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Shuffle.normalized
#print axioms SHEUnified.L14Increment.Shuffle.sample_event
#print axioms SHEUnified.L14Increment.Shuffle.sample_eq

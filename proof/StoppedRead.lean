import RatePastStop

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {G : ℝ → Ω → ℝ}

/-- Recover the entire localization structure from a stopped log-density
identification. The stop is valued in NNReal, as is the PRM cost stop. -/
def RatePast.local_of_stopped (hp : RatePast F p)
    (ha : ∀ᵐ ω ∂P, IntegrableOn (fun u => p u ω) (Ioc 0 T))
    (hg : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, 0 ≤ G t ω)
    (τ : ℕ → Ω → ℝ≥0) (hs : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T ≤ τ n ω)
    (M : ℕ → ℝ≥0 → Ω → ℝ) (hm : ∀ n, Martingale (M n) F P)
    (hn : ∀ n, ∀ᵐ ω ∂P, ∀ s, 0 ≤ M n s ω)
    (he : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      M n t.toNNReal ω = Real.exp (-G (min t (τ n ω)) ω -
        ∫ u in Ioc 0 (min t (τ n ω : ℝ)), p u ω)) :
    LocalExp P F p (fun t ω => Real.exp (-G t ω)) T := by
  let r := fun n ω => (τ n ω : ℝ)
  have me (n : ℕ) : Measurable (r n) := (physical_stop (hs n)).1
  have eq (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ ω ∂P, expRead (M n) (killedRate p (r n)) t ω = Real.exp (-G (min t (r n ω)) ω) := by
    filter_upwards [he n t ht] with ω hw
    rw [expRead, killed_charge,hw, ← Real.exp_add]
    congr 1
    dsimp only [r]
    ring
  refine ⟨r,M,me,hc,hm,hn,ha,fun n t ht => hp.at_stop (hs n) ht.1.le,
    fun n => weight_joint (killed_joint hp.joint (me n)),?_,?_,?_⟩
  · intro n t ht
    exact (Real.measurable_exp.comp (fixed_charge (killed_joint hp.joint (me n)) t)).mul
      (((hm n).stronglyAdapted t.toNNReal).measurable.mono (F.le _) le_rfl)
  · intro n t ht
    filter_upwards [eq n t ht,hg] with ω hw hg'
    rw [hw,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff,neg_nonpos]
    exact hg' _ ⟨le_min ht.1 (τ n ω).coe_nonneg,(min_le_left ..).trans ht.2⟩
  · intro n t ht
    filter_upwards [eq n t ht] with ω hw hh
    rwa [min_eq_left hh] at hw

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.RatePast.local_of_stopped
#print axioms Unified.Theory13.DC30.RatePast.local_of_stopped

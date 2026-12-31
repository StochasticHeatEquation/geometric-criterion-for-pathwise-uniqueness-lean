import DS5R17Weighted

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Group06.Disjoint
open DS5.Success.V8 (pullMass)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.WhitePush
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {t v : ℝ≥0} {D : Set Ω} {θ η : Ω → Ω}
    {Z : ℝ≥0 → Ω → ℝ}

/-- Transport the stopping times as in STV8SiteLocal, with the likelihood
    martingale identity in place of measure preservation. -/
theorem Change.loc (c : Change P F t D θ η) (hz : LocalOn P F t v Z) :
    LocalOn P F t v (pullMass D η Z) := by
  classical
  obtain ⟨τ,mono,stop,first,last,mart⟩ := hz
  let σ := fun n w => if w ∈ D then τ n (η w) else ⊤
  have lo (n : ℕ) (w : Ω) : (t : WithTop ℝ≥0) ≤ σ n w := by
    unfold σ
    split
    · exact first _ _
    · exact le_top
  refine ⟨σ,?_,?_,lo,?_,?_⟩
  · intro i j le w
    unfold σ
    split
    · exact mono le _
    · exact le_rfl
  · intro n i
    by_cases hi : t ≤ i
    · have eq : {w | σ n w ≤ ↑i} = D ∩ η ⁻¹' {w | τ n w ≤ ↑i} := by
        ext w
        by_cases hw : w ∈ D
        · simp [σ,hw]
        · simp [σ,hw]
          exact not_le.mpr (WithTop.coe_lt_top i)
      rw [eq]
      exact (F.mono hi _ c.dst).inter (c.inverse i (stop n i))
    · have eq : {w | σ n w ≤ ↑i} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun w hw => hi (WithTop.coe_le_coe.mp ((lo n w).trans hw))
      rw [eq]
      exact @MeasurableSet.empty Ω (F i)
  · filter_upwards [c.abs.ae (show ∀ᵐ w ∂P, ∀ᶠ n in atTop, (v : WithTop ℝ≥0) ≤ τ n w from last)]
      with w hw
    by_cases hd : w ∈ D
    · simpa only [σ,ite_eq_left hd] using hw
    · exact Eventually.of_forall fun n => by simp only [σ,ite_eq_right hd]; exact le_top
  · intro n
    have eq : stoppedProcess (pullMass D η Z) (σ n) =
        pullMass D η (stoppedProcess Z (τ n)) := by
      funext r w
      by_cases hw : w ∈ D <;> simp [stoppedProcess,σ,pullMass,hw]
    rw [eq]
    exact c.mart (Z:=stoppedProcess Z (τ n)) (mart n)



end DS5.WhitePush

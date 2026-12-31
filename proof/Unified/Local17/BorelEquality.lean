import Unified.Local17.WeakBorel

/-! Weak Borel sets and the measurable space used by the state kernels
coincide. In the reverse inclusion the countable evaluation map need not
be continuous. Converging coordinate sequences suffice, by Portmanteau. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

private def coordinates (μ : FM) : ℝ≥0 × (ℚ × ℚ → ℝ≥0) :=
  (μ.mass, fun q => μ.normalize (Ioo (q.1:ℝ) (q.2:ℝ)))

private theorem coordinates_meas : Measurable coordinates := by
  classical
  have ev (A : Set ℝ) (hA : MeasurableSet A) : Measurable (fun μ : FM => μ A) :=
    ((Measure.measurable_coe hA).comp
      (show Measurable (fun μ : FM => μ.toMeasure) from measurable_subtypeVal)).ennreal_toNNReal
  have mm : Measurable (fun μ : FM => μ.mass) := ev univ MeasurableSet.univ
  unfold coordinates
  refine mm.prodMk (measurable_pi_iff.mpr fun q => ?_)
  let A := Ioo (q.1:ℝ) (q.2:ℝ)
  have e : (fun μ : FM => μ.normalize A) =
      fun μ => if μ ≠ 0 then μ.mass⁻¹ * μ A else (0 : FM).normalize A := by
    funext μ
    by_cases h : μ = 0
    · simp only [h,ne_eq,not_true_eq_false,ite_false]
    rw [ite_eq_left h,μ.normalize_eq_of_ne_zero h]
  change Measurable (fun μ : FM => μ.normalize A)
  rw [e]
  exact Measurable.ite nonzero_meas (mm.inv.mul (ev _ measurableSet_Ioo)) measurable_const

private theorem weak_of_coordinates {u : ℕ → FM} {μ : FM}
    (h : Tendsto (coordinates ∘ u) atTop (𝓝 (coordinates μ))) : Tendsto u atTop (𝓝 μ) := by
  have mass := h.fst_nhds
  have tests := h.snd_nhds
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    (μ := μ) (μs := u) ?_ mass
  apply Real.isPiSystem_Ioo_rat.tendsto_probabilityMeasure_of_tendsto_of_mem
  · exact fun _ hA => (Real.isTopologicalBasis_Ioo_rat.isOpen hA).measurableSet
  · intro A hA x hx
    obtain ⟨B,hB,hxB,sub⟩ := Real.isTopologicalBasis_Ioo_rat.mem_nhds_iff.mp (hA.mem_nhds hx)
    exact ⟨B,hB,(Real.isTopologicalBasis_Ioo_rat.isOpen hB).mem_nhds hxB,sub⟩
  · intro A hA
    obtain ⟨a,hA⟩ := mem_iUnion.mp hA
    obtain ⟨b,hA⟩ := mem_iUnion.mp hA
    obtain ⟨_,hA⟩ := mem_iUnion.mp hA
    rw [mem_singleton_iff] at hA
    subst A
    exact tendsto_pi_nhds.mp tests (a,b)

theorem weak_le_giry : borel FM ≤ (inferInstance : MeasurableSpace FM) := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  change IsOpen A at hA
  have e : A = coordinates ⁻¹' (closure (coordinates '' Aᶜ))ᶜ := by
    ext μ
    constructor
    · intro hμ bad
      obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp bad
      have pre : ∀ n, ∃ x ∈ Aᶜ, coordinates x = v n := hv
      choose u hu eq using pre
      have hvu : coordinates ∘ u = v := funext eq
      rw [← hvu] at lim
      have tc : Tendsto u atTop (𝓝 μ) := weak_of_coordinates lim
      exact (isClosed_compl_iff.mpr hA).mem_of_tendsto tc (.of_forall hu) hμ
    · intro h
      by_contra hn
      exact h (subset_closure (mem_image_of_mem coordinates (show μ ∈ Aᶜ from hn)))
  rw [e]
  exact coordinates_meas isClosed_closure.isOpen_compl.measurableSet

theorem giry_eq_weak : (inferInstance : MeasurableSpace FM) = borel FM :=
  le_antisymm giry_le_weak weak_le_giry

theorem state_eq_weak : (inferInstance : MeasurableSpace State) = borel State := by
  let _ : BorelSpace FM := ⟨giry_eq_weak⟩
  exact BorelSpace.measurable_eq

theorem weak_submarkov {K : Law} {b : ℝ} (k : ℝ)
    (prob : ∀ μ : State, K (1-b).toNNReal μ.val univ = 1) :
    (∀ μ, transition K k b μ univ ≤ 1) ∧
    ∀ A : Set State, @MeasurableSet State (borel State) A →
      @Measurable State ℝ≥0∞ (borel State) inferInstance (fun μ => transition K k b μ A) := by
  refine ⟨subprob prob k,fun A hA => ?_⟩
  rw [← state_eq_weak] at hA ⊢
  exact (transition K k b).measurable_coe hA

end Unified.Local17.Physical

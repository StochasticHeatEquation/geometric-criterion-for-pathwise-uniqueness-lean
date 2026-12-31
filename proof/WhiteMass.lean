import WhiteLattice

/-! The terminal test g=1 on the actual regularized white equation.
A single predictable L² input on (0,2) realizes every stopped mass
increment. Its martingale property is used under the original law. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30
open Couple
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {μ : FiniteMeasure ℝ} {ξ γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem mean_one (μ : FiniteMeasure ℝ) :
    (∫ _ : ℝ, (1:ℝ) ∂(μ : Measure ℝ)) = μ.mass := by
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass]
  rfl

theorem field_energy (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ X u) {t : ℝ} (ht : 0 < t) :
    MemLp (frame t (realField u)) 2 (planeNoise P) :=
  unstop_moment ht hξ hg hg' (real_pred h.paths.predictable) (native_energy hξ hg hg' h)
    (weak_local_line ht hξ hg hg' h)

omit m in
theorem mass_kernel (u : Paths.Field Ω) (ξ γ : ℝ) {t : ℝ} (ht : t ≤ 2) (z : ℝ × Ω × ℝ) :
    weightedBurn (lineTest t 1) t ξ γ (realField u) z =
      before t z.1 (burn 2 ξ γ (realField u) z) := by
  by_cases h : z.1 ∈ Ioo 0 t
  · have h2 : z.1 ∈ Ioo (0:ℝ) 2 := ⟨h.1,h.2.trans_le ht⟩
    have h' : z.1 ∈ Ico (0:ℝ) t := ⟨h.1.le,h.2⟩
    simp only [weightedBurn,lineTest,ite_eq_left h.2,show ∀ x : ℝ, (1 : ℝ →ᵇ ℝ) x = (1:ℝ) from fun _ => rfl,
      mul_one,heat_mass (sub_pos.mpr h.2),one_mul,before,ite_eq_left h',burn,frame_value,
      ite_eq_left h,ite_eq_left h2]
  · rw [weightedBurn,burn_confined _ _ _ _ z h,mul_zero]
    by_cases h2 : z.1 ∈ Ioo (0:ℝ) 2
    · have hn : z.1 ∉ Ico 0 t := fun e => h ⟨h2.1,e.2⟩
      simp [before,hn]
    · simp [before,burn_confined _ _ _ _ z h2]

theorem white_mass_read (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ X u) (s : ℝ≥0) (hs : s ≤ 2) :
    Reads W (fun ω => ((X s ω).mass : ℝ) - μ.mass)
      (fun z => before s z.1 (burn 2 ξ γ (realField u) z)) := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with he|ht
  · subst s
    refine reads_congr (reads_zero W) ?_ (ae_of_all _ fun z => by simp [before])
    filter_upwards [h.paths.initial] with ω hω
    simp [hω]
  have ht' := NNReal.coe_pos.mpr ht
  have hs' : (s:ℝ) ≤ 2 := by exact_mod_cast hs
  have hi := field_energy hξ hg hg' h ht'
  have hr := terminal_from_slices ht' h.paths (burn_L2 hξ hg hg' hi)
    (unstop_line ht' hξ hg hg' (real_pred h.paths.predictable) hi
      (weak_local_line ht' hξ hg hg' h)) 1
  refine reads_congr hr (ae_of_all _ fun ω => ?_) (ae_of_all _ (fun z => (mass_kernel u ξ γ hs' z).symm))
  simp only [observe,heatAverage,show ∀ x : ℝ, (1 : ℝ →ᵇ ℝ) x = (1:ℝ) from fun _ => rfl,mul_one,heat_mass ht',
    Real.toNNReal_coe,mean_one]

theorem white_mass_two (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : WhiteEquation W (shifted Set.univ ξ γ) μ X u) :
    Martingale (fun t ω => ((X (min t 2) ω).mass : ℝ)) F P := by
  have p := (nonlinear_fb (T := 2) P F hξ hg hg').pred (real_pred h.paths.predictable)
  have i := (nonlinear_fb (T := 2) P F hξ hg hg').mem (real_pred h.paths.predictable)
    (field_energy hξ hg hg' h (by norm_num))
  have hm := (integralProcess_martingale W p i).add (martingale_const F P (μ.mass : ℝ))
  have he (t : ℝ≥0) : (fun ω => ((X (min t 2) ω).mass : ℝ)) =ᵐ[P]
      (fun ω => integralProcess W p i t ω + (μ.mass : ℝ)) := by
    have hb : burn 2 ξ γ (realField u) =ᵐ[planeNoise P]
        zeroExtendField (nonlinear 2 ξ γ (realField u)) := by rw [nonlinear_eq]
    have hr := window_read (W := W) p i hb (t:ℝ)
      (Y := integralUpTo W p i (t:ℝ).toNNReal) EventuallyEq.rfl
    have hr' : Reads W (fun ω => ((X (min t 2) ω).mass : ℝ) - μ.mass)
        (fun z => before t z.1 (burn 2 ξ γ (realField u) z)) := by
      refine reads_congr (white_mass_read hξ hg hg' h _ (min_le_right t 2))
        EventuallyEq.rfl (ae_of_all _ fun z => ?_)
      by_cases hz : z.1 ∈ Ioo (0:ℝ) 2
      · simp [before,lt_min_iff,hz.2]
      · simp [before,burn_confined _ _ _ _ z hz]
    have hv := reads_unique hr' hr
    rw [Real.toNNReal_coe] at hv
    filter_upwards [hv,integralProcess_ae W p i t] with ω hw hj
    exact sub_eq_iff_eq_add.mp (hw.trans hj)
  refine ⟨?_,fun {s t} hst => (condExp_congr_ae (he t)).trans ((hm.2 hst).trans (he s).symm)⟩
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm.1 t).measurable hA)
  filter_upwards [he t] with ω hw
  exact show ((X (min t 2) ω).mass : ℝ) ∈ A ↔ integralProcess W p i t ω + (μ.mass : ℝ) ∈ A
    from by rw [hw]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.white_mass_read
#print axioms Unified.Theory12.DC30.white_mass_read
#check Unified.Theory12.DC30.white_mass_two
#print axioms Unified.Theory12.DC30.white_mass_two

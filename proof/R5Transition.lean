import R5All
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

def stepEvent (U : Paths.Process Ω) (b k L K θ u y : ℝ) (i : ℕ) : Set Ω :=
  atBox U b k L u y (i+1) ∩ {z | ∀ n ≤ i, ∀ w ∈ Set.Icc (u-b^i) (u-b^(i+1)),
    |(b^n)^(-k)*Localized.heat (U w.toNNReal z) (127*b^n+(u-w)) y - Rtest U b k u y n i z| /
      (1+Rtest U b k u y n i z) ≤ K*θ^(i-n)}

theorem transition (ad : Adapted F U) (hb : 0 < b) (hb' : b < 1)
    {i : ℕ} {u y : ℝ}
    (gm : MeasurableSet (stepEvent U b k L K θ u y i))
    (hp : ∀ᵐ z ∂P.restrict (atBox U b k L u y i),
      b^r ≤ (P[(stepEvent U b k L K θ u y i).indicator (fun _ => (1:ℝ)) |
        F (clock b u i)]) z) :
    ∀ᵐ z ∂P.restrict (prefixEvent (tests U b k L K θ u y) i),
      b^r ≤ prob P F b u (tests U b k L K θ u y) i z := by
  have sub : stepEvent U b k L K θ u y i ⊆ tests U b k L K θ u y (i+1) := by
    intro z hz
    refine ⟨hz.1,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    have h := hz.2 n hn (u-b^(i+1)) ⟨sub_le_sub_left
      (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ i)) _,le_rfl⟩
    rw [sub_sub_cancel] at h
    have t : 0 ≤ Rtest U b k u y n i z :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => heatKernel_nonneg _ _)
    have l := (le_abs_self _).trans ((div_le_iff₀ (by positivity : 0 < 1+Rtest U b k u y n i z)).mp h)
    rw [mul_comm (K*_)] at l
    exact (sub_le_iff_le_add'.mp l)
  have a : (stepEvent U b k L K θ u y i).indicator (fun _ => (1:ℝ)) ≤ᵐ[P]
      hit (tests U b k L K θ u y) (i+1) := by
    filter_upwards with z
    by_cases hz : z ∈ stepEvent U b k L K θ u y i
    · simp only [hit,Set.indicator_of_mem hz,Set.indicator_of_mem (sub hz),le_refl]
    rw [Set.indicator_of_notMem hz]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have e := condExp_mono (m:=F (clock b u i)) ((integrable_const _).indicator gm)
    ((integrable_const _).indicator (F.le _ _ (tests_meas ad hb hb' k L K θ u y (i+1)))) a
  apply ae_restrict_of_ae_restrict_of_subset (t:=atBox U b k L u y i)
  · intro z hz
    cases i with
    | zero => exact hz 0 le_rfl
    | succ j => exact (hz _ le_rfl).1
  filter_upwards [hp,ae_restrict_of_ae e] with z hz he using hz.trans he
#print axioms transition
end RectangleScreen

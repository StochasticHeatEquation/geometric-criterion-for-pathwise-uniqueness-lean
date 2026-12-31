import LinearOrder

/-! Deterministic solution of the driven discrete heat equation for an
arbitrary continuous additive primitive. No differentiability of J. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix Matrix.Norms.Operator
namespace Unified.Theory12.DC30
variable {n : ℕ}

def massOp (n : ℕ) := gen (sites n) (1/(n:ℝ))

theorem reverse_time (n : ℕ) (t : ℝ) : semigroup n t * semigroup n (-t) = 1 := by
  let G := massOp n
  change NormedSpace.exp (t • G) * NormedSpace.exp ((-t) • G) = 1
  have he := NormedSpace.exp_add_of_commute (Commute.refl (t • G)).neg_right
  rw [neg_smul]
  exact he.symm.trans (by rw [add_neg_cancel,NormedSpace.exp_zero])

theorem flux_first (n : ℕ) (t : ℝ) : flux n t = massOp n * semigroup n t := by
  have h : Commute (t • massOp n) (massOp n) := (Commute.refl _).smul_left _
  exact h.exp_left.eq

def forcingPath (J : ℝ≥0 → sites n → ℝ) (s : ℝ) :=
  semigroup n (-s) *ᵥ (massOp n *ᵥ J s.toNNReal)

def moving (x : sites n → ℝ) (J : ℝ≥0 → sites n → ℝ) (t : ℝ) (i : sites n) :=
  x i + ∫ s in (0:ℝ)..t, forcingPath J s i

def homogeneous (x : sites n → ℝ) (J : ℝ≥0 → sites n → ℝ) (t : ℝ) :=
  semigroup n t *ᵥ moving x J t

def evolveGrid (x : sites n → ℝ) (J : ℝ≥0 → sites n → ℝ) (t : ℝ≥0) :=
  homogeneous x J t + J t

variable {J : ℝ≥0 → sites n → ℝ}

theorem force_cont (hj : ∀ i, Continuous (fun t => J t i)) (i : sites n) :
    Continuous (fun s => forcingPath J s i) := by
  simp only [forcingPath,Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ fun k _ =>
    ((entry_cont i k).comp continuous_neg).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((hj j).comp continuous_real_toNNReal))

theorem moving_deriv (x : sites n → ℝ) (hj : ∀ i, Continuous (fun t => J t i))
    (i : sites n) (t : ℝ) :
    HasDerivAt (fun r => moving x J r i) (forcingPath J t i) t := by
  have h := force_cont hj i
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add _

theorem homogeneous_deriv (x : sites n → ℝ) (hj : ∀ i, Continuous (fun t => J t i))
    (i : sites n) (t : ℝ) : HasDerivAt (fun s => homogeneous x J s i)
    ((massOp n *ᵥ (homogeneous x J t + J t.toNNReal)) i) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (entry_deriv i k t).mul (moving_deriv x hj k t))
  have h : HasDerivAt (fun s => homogeneous x J s i)
      ((flux n t *ᵥ moving x J t) i + (semigroup n t *ᵥ forcingPath J t) i) t := by
    simp only [homogeneous,Matrix.mulVec,dotProduct,Finset.sum_add_distrib] at hd ⊢
    exact hd
  rw [flux_first,forcingPath,Matrix.mulVec_mulVec,reverse_time,Matrix.one_mulVec] at h
  rw [Matrix.mulVec_add,Pi.add_apply,homogeneous,Matrix.mulVec_mulVec]
  exact h

theorem evolve_cont (x : sites n → ℝ) (hj : ∀ i, Continuous (fun t => J t i))
    (i : sites n) : Continuous (fun t => evolveGrid x J t i) := by
  have h : Continuous (fun s => homogeneous x J s i) :=
    continuous_iff_continuousAt.mpr fun s => (homogeneous_deriv x hj i s).continuousAt
  exact (h.comp NNReal.continuous_coe).add (hj i)

theorem evolve_heat (x : sites n → ℝ) (hj : ∀ i, Continuous (fun t => J t i)) (T : ℝ≥0) :
    HeatPath (1/n) T x (evolveGrid x J) J 0 := by
  intro t _ i
  let g (s : ℝ) := heatDrift (1/n) (evolveGrid x J) i s
  have h : (∫ s in (0:ℝ)..t, g s) = homogeneous x J t i - homogeneous x J 0 i := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => homogeneous x J s i) (f' := g) ?_
      ((heatDrift_cont _ (evolve_cont x hj) i).intervalIntegrable _ _)
    intro s hs
    have hs' := hs
    rw [uIcc_of_le t.coe_nonneg] at hs'
    have e : g s = (massOp n *ᵥ (homogeneous x J s + J s.toNNReal)) i := by
      simp only [g,heatDrift,evolveGrid,massOp,gen_test,Real.coe_toNNReal _ hs'.1]
    rw [e]
    exact homogeneous_deriv x hj i s
  have hz : homogeneous x J 0 i = x i := by
    simp [homogeneous,semigroup,moving]
  rw [hz] at h
  change homogeneous x J t i + J t i = x i + (∫ s in (0:ℝ)..t, g s) + J t i + 0
  rw [h]
  ring

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.evolve_heat
#print axioms Unified.Theory12.DC30.evolve_heat

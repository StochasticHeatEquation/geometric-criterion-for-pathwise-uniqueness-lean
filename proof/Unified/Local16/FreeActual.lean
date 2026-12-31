import Actual.DensityEstimates
import Actual.WeakExistence
import Unified.Local16.FreeLink
import Lean.Util.CollectAxioms

/- This file is an input for the unified project. replay_free.py redirects only
the imported Actual module paths for the isolated Foundation build. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Gaussian SheTheorem
open SHEClosed.Actual SHEClosed.Joint Unified.Shift Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {T : ℝ≥0} {α : Index} {q γ c D : ℝ} {n : ℕ} {g : ℝ → ℝ} {ψ : Fin n → ℝ → ℝ}

theorem stable_free_input {N : MarkedPRM α P F} (h : Unified.Stable.LocalWeakSolution N γ μ X u)
    (ht : 0 < T) (hq : 1 < q) (hq' : q < α.val) :
    FreeDensity P X μ T (scaling α.val γ) γ q (jumpBound α γ q) (profile X ht) := by
  obtain ⟨hm,hd,_,hw⟩ := (stable_density_estimates h).1 T ht
  exact ⟨hm.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl,hd,
    fun x => (hw x).1.integrable,fun x => (hw x).1.mean,
    fun x => (hw x).1.moment q ⟨hq.le,hq'⟩⟩

theorem stable_free_segment (α : Index) (hγ : 1/α.val ≤ γ ∧ γ < 1) (hq : 1 < q) (hq' : q < α.val)
    (hf : ∀ i, Bright (ψ i)) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap D M ∧
    ∀ {Λ : Type v} [mΛ : MeasurableSpace Λ] {P : Measure Λ} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 mΛ} [F.IsComplete P] [F.IsRightContinuous]
      {N : MarkedPRM α P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Λ}
      {u : Paths.Field Λ} {T : ℝ≥0}, (T:ℝ) ∈ Icc (1/2:ℝ) 1 →
      c*M ≤ pair μ g → pair μ (heatKernel 64) ≤ D*M →
      Unified.Stable.LocalWeakSolution N γ μ X u → 1/2 ≤ P.real {w | X T w ∈ freeTarget ψ d (freeCap D M)} := by
  have ha : 0 < (α.val:ℝ) := zero_lt_one.trans α.property.1
  have hb : (α.val:ℝ) ≤ 2 := α.property.2.le
  have hk : 0 ≤ scaling α.val γ := by
    unfold scaling
    exact div_nonneg (by linarith) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (mul_le_of_le_one_right ha.le hγ.2.le)))
  have hn : 0 ≤ γ := (one_div_nonneg.mpr ha.le).trans hγ.1
  filter_upwards [free_segment.{v} hf hg hc hD hk ⟨hn,hγ.2⟩ hq (jumpBound α γ q) d] with M h
  refine ⟨h.1,h.2.1,?_⟩
  intro Λ mΛ Q hQ G hG hR Z ν Y v' t ht hv hu sol
  have hpos : 0 < t := NNReal.coe_pos.mp (by linarith [ht.1])
  exact h.2.2 ht hv hu (stable_free_input sol hpos hq hq')

theorem stable_free_kernel (α : Index) (hγ : 1/α.val ≤ γ ∧ γ < 1) (hq : 1 < q) (hq' : q < α.val)
    (hf : ∀ i, Bright (ψ i)) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap D M ∧
    ∀ (t : ℝ≥0), (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ν : FiniteMeasure ℝ,
      c*M ≤ pair ν g → pair ν (heatKernel 64) ≤ D*M →
      1/2 ≤ (jumpKernel.{0} (b := α) hγ t ν).real (freeTarget ψ d (freeCap D M)) := by
  filter_upwards [stable_free_segment.{0} α hγ hq hq' hf hg hc hD d] with M h
  refine ⟨h.1,h.2.1,fun t ht ν hv hu => ?_⟩
  have hz : ν ≠ 0 := by
    intro hn
    rw [hn] at hv
    exact (mul_pos hc h.1).not_ge (by simpa [pair,FiniteMeasure.toMeasure_zero] using hv)
  obtain ⟨Λ,mΛ,Q,hQ,G,hG,hR,Z,Y,v',sol⟩ := Tight.stable_nonempty ν α hz hγ.1 hγ.2
  exact free_kernel (jump_from_state ((jump_start_iff.mp sol).2) t) sol.paths.adapted hf
    (h.2.2 ht hv hu sol.weakSolution)

theorem gaussian_free_input {W : WhiteNoise P F} (h : Unified.Gaussian.WeakSolution W γ μ X u)
    (ht : 0 < T) (hq : 1 < q) :
    FreeDensity P X μ T (scaling 2 γ) γ q (whiteBound γ q) (profile X ht) := by
  obtain ⟨hm,hd,_,hw⟩ := (gaussian_density_estimates h).1 T ht
  exact ⟨hm.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl,hd,
    fun x => (hw x).1.integrable,fun x => (hw x).1.mean,
    fun x => (hw x).1.moment q hq.le⟩

theorem gaussian_free_segment (hγ : 1/2 ≤ γ ∧ γ < 1) (hq : 1 < q)
    (hf : ∀ i, Bright (ψ i)) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap D M ∧
    ∀ {Λ : Type v} [mΛ : MeasurableSpace Λ] {P : Measure Λ} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 mΛ} [F.IsComplete P] [F.IsRightContinuous]
      {W : WhiteNoise P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Λ}
      {u : Paths.Field Λ} {T : ℝ≥0}, (T:ℝ) ∈ Icc (1/2:ℝ) 1 →
      c*M ≤ pair μ g → pair μ (heatKernel 64) ≤ D*M →
      Unified.Gaussian.WeakSolution W γ μ X u → 1/2 ≤ P.real {w | X T w ∈ freeTarget ψ d (freeCap D M)} := by
  have ha : 0 < (2:ℝ) := by norm_num
  have hb : (2:ℝ) ≤ 2 := le_rfl
  have hk : 0 ≤ scaling 2 γ := by
    unfold scaling
    exact div_nonneg (by linarith) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (mul_le_of_le_one_right ha.le hγ.2.le)))
  have hn : 0 ≤ γ := (one_div_nonneg.mpr ha.le).trans hγ.1
  filter_upwards [free_segment.{v} hf hg hc hD hk ⟨hn,hγ.2⟩ hq (whiteBound γ q) d] with M h
  refine ⟨h.1,h.2.1,?_⟩
  intro Λ mΛ Q hQ G hG hR Z ν Y v' t ht hv hu sol
  have hpos : 0 < t := NNReal.coe_pos.mp (by linarith [ht.1])
  exact h.2.2 ht hv hu (gaussian_free_input sol hpos hq)

theorem gaussian_free_kernel (hγ : 1/2 ≤ γ ∧ γ < 1) (hq : 1 < q)
    (hf : ∀ i, Bright (ψ i)) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 0 < freeCap D M ∧
    ∀ (t : ℝ≥0), (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ν : FiniteMeasure ℝ,
      c*M ≤ pair ν g → pair ν (heatKernel 64) ≤ D*M →
      1/2 ≤ (whiteKernel.{0} hγ t ν).real (freeTarget ψ d (freeCap D M)) := by
  filter_upwards [gaussian_free_segment.{0} hγ hq hf hg hc hD d] with M h
  refine ⟨h.1,h.2.1,fun t ht ν hv hu => ?_⟩
  have hz : ν ≠ 0 := by
    intro hn
    rw [hn] at hv
    exact (mul_pos hc h.1).not_ge (by simpa [pair,FiniteMeasure.toMeasure_zero] using hv)
  obtain ⟨Λ,mΛ,Q,hQ,G,hG,hR,Z,Y,v',sol⟩ := Tight.gaussian_nonempty ν hz hγ.1 hγ.2
  exact free_kernel (white_from_state ((white_start_iff.mp sol).2) t) sol.paths.adapted hf
    (h.2.2 ht hv hu sol.weakSolution)

theorem stable_free_seeds (α : Index) (hγ : 1/α.val ≤ γ ∧ γ < 1)
    {L : ℝ} (hL : 0 < L) (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) :
    FreeOnSeeds (jumpKernel.{0} (b := α) hγ) L ψ d := by
  have hq : 1 < (1+α.val)/2 := by linarith [α.property.1]
  have hr : (1+α.val)/2 < α.val := by linarith [α.property.1]
  exact free_on_seeds _ L ψ d fun R => stable_free_kernel α hγ hq hr hf (seed_test R)
    (by positivity) (by positivity) d

theorem gaussian_free_seeds (hγ : 1/2 ≤ γ ∧ γ < 1)
    {L : ℝ} (hL : 0 < L) (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) :
    FreeOnSeeds (whiteKernel.{0} hγ) L ψ d := by
  exact free_on_seeds _ L ψ d fun R => gaussian_free_kernel hγ (by norm_num : (1:ℝ)<3/2)
    hf (seed_test R) (by positivity) (by positivity) d

/-- The stable two-stage event in unscaled coordinates, with no
abstract transition or density hypothesis. -/
theorem stable_first_free (α : Index) (hγ : 1/α.val ≤ γ ∧ γ < 1)
    {L : ℝ} (hL : 0 < L) (hne : (zoomBox L).Nonempty)
    (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) :
    ∃ R : ℕ, ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ 0 < freeCap (8*(1+L)) M ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
    ∃ p : ℝ, 0 < p ∧ ∀ {Λ : Type} [mΛ : MeasurableSpace Λ] {G : Filtration ℝ≥0 mΛ}
      {Q : Measure Λ} [IsProbabilityMeasure Q] [G.IsComplete Q] [G.IsRightContinuous]
      {N : MarkedPRM α Q G} {ν : FiniteMeasure ℝ} {Y : Paths.Process Λ} {v : Paths.Field Λ},
      ν ∈ zoomBox L → Unified.Stable.Solution N γ ν Y v →
      ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 →
      p ≤ Q.real {w | Y δ.toNNReal w ∈ amplified (seed R) L 8 M ∧
        Y (δ.toNNReal+t) w ∈ freeTarget ψ d (freeCap (8*(1+L)) M)} :=
  first_free α hγ hL hne hf d (stable_free_seeds α hγ hL hf d)

end Unified.Local16.Control

#check Unified.Local16.Control.stable_free_input
#print axioms Unified.Local16.Control.stable_free_input
#check Unified.Local16.Control.gaussian_free_input
#print axioms Unified.Local16.Control.gaussian_free_input
#check Unified.Local16.Control.stable_free_segment
#print axioms Unified.Local16.Control.stable_free_segment
#check Unified.Local16.Control.gaussian_free_segment
#print axioms Unified.Local16.Control.gaussian_free_segment
#check Unified.Local16.Control.stable_free_kernel
#print axioms Unified.Local16.Control.stable_free_kernel
#check Unified.Local16.Control.gaussian_free_kernel
#print axioms Unified.Local16.Control.gaussian_free_kernel
#check Unified.Local16.Control.stable_free_seeds
#print axioms Unified.Local16.Control.stable_free_seeds
#check Unified.Local16.Control.gaussian_free_seeds
#print axioms Unified.Local16.Control.gaussian_free_seeds
#check Unified.Local16.Control.stable_first_free
#print axioms Unified.Local16.Control.stable_first_free

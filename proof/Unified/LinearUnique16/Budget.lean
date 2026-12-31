import Unified.LinearUnique16.Grid
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

variable {a : ℝ≥0} {r : ℕ → ℝ≥0} {Q : Rows A} {g : Plane → ℝ}

def spatialHeat (d y z : ℝ) := ENNReal.ofReal (heatKernel d (y-z))

lemma spatial_meas (d : ℝ) : Measurable (Function.uncurry (spatialHeat d)) :=
  (heatMeas.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))).ennreal_ofReal

lemma spatial_row {d : ℝ} (h : 0 < d) (y : ℝ) :
    (∫⁻ z in D, spatialHeat d y z) ≤ 1 := by
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  unfold spatialHeat
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sub h y)
    (ae_of_all _ (fun z => heatKernel_nonneg d (y-z))),integral_heatKernel_sub h y,
    ENNReal.ofReal_one]

lemma spatial_col {d : ℝ} (h : 0 < d) (z : ℝ) :
    (∫⁻ y in D, spatialHeat d y z) ≤ 1 := by
  refine le_trans (le_of_eq (lintegral_congr ?_)) (spatial_row h z)
  intro y
  unfold spatialHeat
  rw [← heatKernel_neg d (y-z),neg_sub]

lemma spatial_cauchy {ρ : Measure ℝ} {u v : ℝ → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ q, u q * v q ∂ρ)^2 ≤ (∫⁻ q, u q ∂ρ) * ∫⁻ q, u q * v q ^ 2 ∂ρ := by
  let w := fun q => u q ^ (1/2:ℝ)
  have hw : Measurable w := hu.pow_const _
  have hh := pow_le_pow_left₀ zero_le (ENNReal.lintegral_mul_le_Lp_mul_Lq ρ
    Real.HolderConjugate.two_two hw.aemeasurable (hw.mul hv).aemeasurable) 2
  have he (q) : w q * (w q * v q) = u q * v q := by
    rw [← mul_assoc,← sq]
    exact congrArg (· * v q) (halfSq _)
  simp only [Pi.mul_apply,he,mul_pow,halfSq,ENNReal.rpow_ofNat,w] at hh
  exact hh

set_option maxHeartbeats 900000 in
lemma test_sq (hd : KernelDom Q) (hf : Measurable f) (t s : ℝ≥0) :
    (∫⁻ y in D, ‖propTest D Q f t s y‖ₑ ^ 2) ≤ ∫⁻ y in D, ‖f y‖ₑ ^ 2 := by
  by_cases he : s = t
  · simp [propTest,he]
  by_cases hs : s < t
  · let d := (t:ℝ)-s
    have h : 0 < d := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
    have hm : Measurable (Function.uncurry (fun y z => spatialHeat d y z * ‖f z‖ₑ ^ 2)) :=
      (spatial_meas d).mul ((hf.comp measurable_snd).eNorm.pow_const _)
    refine le_trans (b:=∫⁻ y in D, ∫⁻ z in D, spatialHeat d y z * ‖f z‖ₑ ^ 2) ?_ ?_
    · apply lintegral_mono
      intro y
      have hy : Measurable (spatialHeat d y) := by
        have hy' := (spatial_meas d).comp (show Measurable (fun z : ℝ => (y,z)) from
          measurable_const.prodMk measurable_id)
        simpa only [Function.comp_def,Function.uncurry] using hy'
      have h1 : ‖propTest D Q f t s y‖ₑ ≤ ∫⁻ z in D, spatialHeat d y z * ‖f z‖ₑ := by
        rw [propTest,ite_eq_right he,ite_eq_left hs]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
        rw [eNorm_mul,← ofReal_norm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hd t s hs y z)) zero_le
      exact (pow_le_pow_left₀ zero_le h1 2).trans ((spatial_cauchy hy hf.eNorm).trans
        (mul_le_of_le_one_left zero_le (spatial_row h y)))
    · rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_mono
      intro z
      have hz : Measurable (fun y => spatialHeat d y z) := by
        have hz' := (spatial_meas d).comp (show Measurable (fun y : ℝ => (y,z)) from
          measurable_id.prodMk measurable_const)
        simpa only [Function.comp_def,Function.uncurry] using hz'
      dsimp only
      rw [lintegral_mul_const _ hz]
      exact mul_le_of_le_one_left zero_le (spatial_col h z)
  · simp [propTest,he,hs]

def den (c u : ScalarField Ω) (ω : Ω) (p : Plane) := slice c ω p * slice u ω p

/-- Both state pairings must be allowed for the same bounded Borel test. -/
def Allowed (P : Measure Ω) (T : ℝ≥0) (D : Set ℝ) (c u v : ScalarField Ω) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict D) ∨
    (∀ᵐ ω ∂P, Integrable (den c u ω) (strip T D) ∧ Integrable (den c v ω) (strip T D))

def weighted (Q : Rows A) (D : Set ℝ) (f : ℝ → ℝ) (t : ℝ≥0) (g : Plane → ℝ) (p : Plane) :=
  propTest D Q f t p.1.toNNReal p.2 * g p

lemma weighted_meas (Q : Rows A) (D : Set ℝ) (hf : Measurable f) (t : ℝ≥0)
    (hg : Measurable g) : Measurable (weighted Q D f t g) :=
  ((test_meas Q hf t D).comp
   ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul hg

lemma small_product (x y : ℝ≥0∞) : x * y ≤ x^2 + y^2 := by
  rw [sq,sq]
  rcases le_total x y with h|h
  · exact (mul_le_mul_of_nonneg_right h zero_le).trans (le_add_self)
  · exact (mul_le_mul_of_nonneg_left h zero_le).trans (le_self_add)

lemma sq_cost_ne_top {X : Type*} [MeasurableSpace X] {ρ : Measure X} {u : X → ℝ}
    (hu : MemLp u 2 ρ) : (∫⁻ x, ‖u x‖ₑ ^ 2 ∂ρ) ≠ ∞ := by
  have he := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable).mp hu
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using he.ne

/-- An integrable pathwise envelope in time, uniform in the observation time. -/
def Budget (Q : Rows A) (T : ℝ≥0) (D : Set ℝ) (f : ℝ → ℝ) (g : Plane → ℝ) : Prop :=
  ∃ H : ℝ → ℝ≥0∞, Measurable H ∧ (∫⁻ s in Ioo 0 (T:ℝ), H s) ≠ ∞ ∧
    ∀ t s, (∫⁻ y in D, ‖weighted Q D f t g (s,y)‖ₑ) ≤ H s

lemma budget (hd : KernelDom Q) (hD : MeasurableSet D) (hf : Measurable f)
    (hm : ∀ y, ‖f y‖ ≤ M) (hg : Measurable g) (hg2 : MemLp g 2 (strip T D))
    (ha : MemLp f 2 (volume.restrict D) ∨ Integrable g (strip T D)) :
    Budget Q T D f g := by
  rcases ha with h2|h1
  · let a := ∫⁻ y in D, ‖f y‖ₑ ^ 2
    have hgm := hg.eNorm.pow_const (2:ℕ)
    refine ⟨fun s => a + ∫⁻ y in D, ‖g (s,y)‖ₑ ^ 2,
      measurable_const.add hgm.lintegral_prod_right',?_,?_⟩
    · have hi := sq_cost_ne_top hg2
      rw [strip,lintegral_prod _ hgm.aemeasurable] at hi
      rw [lintegral_add_left measurable_const,lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Ioo]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (sq_cost_ne_top h2) ENNReal.ofReal_ne_top,hi⟩
    intro t s
    have hp : Measurable (propTest D Q f t s.toNNReal) :=
      (test_meas Q hf t D).comp (show Measurable (fun y : ℝ => (s.toNNReal,y)) from measurable_const.prodMk measurable_id)
    refine le_trans (b:=∫⁻ y in D, ‖propTest D Q f t s.toNNReal y‖ₑ ^ 2 + ‖g (s,y)‖ₑ ^ 2) ?_ ?_
    · apply lintegral_mono
      intro y
      simp only [weighted,eNorm_mul]
      exact small_product _ _
    rw [lintegral_add_left (hp.eNorm.pow_const _)]
    exact add_le_add (test_sq hd hf t s.toNNReal) le_rfl
  · refine ⟨fun s => ENNReal.ofReal M * ∫⁻ y in D, ‖g (s,y)‖ₑ,
      measurable_const.mul hg.eNorm.lintegral_prod_right',?_,?_⟩
    · have hi : (∫⁻ p, ‖g p‖ₑ ∂strip T D) ≠ ∞ := h1.hasFiniteIntegral.ne
      rw [strip,lintegral_prod _ hg.eNorm.aemeasurable] at hi
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi
    intro t s
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    simp only [weighted,eNorm_mul]
    rw [← ofReal_norm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (test_bound hd hD hm _ _ _)) zero_le

end Unified.LinearInputs16.Unique

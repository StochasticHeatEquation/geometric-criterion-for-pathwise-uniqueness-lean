import Unified.Local20.BandResolvent

/-! Duality for bounded tests on the infinite spatial line. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {x : T → Plane} {g : T → ℝ} {v : Field}

theorem mix_repr (hx : Measurable x) (hm : Measurable g) (hg : Integrable g μ) :
    (mix μ x g : Field) =ᵐ[slab] (fun y => ∫ z, g z * K 0 (x z) y ∂μ) := by
  let V := fun p : T × Plane =>
    if p.2.1 < 1 then g p.1 * K 0 (x p.1) p.2 else 0
  have hv : Measurable V := Measurable.ite (measurableSet_lt measurable_snd.fst measurable_const)
    ((hm.comp measurable_fst).mul ((K_meas 0).comp ((hx.comp measurable_fst).prodMk measurable_snd)))
    measurable_const
  have he (z : T) : (fun y => V (z,y)) =ᵐ[volume] (g z • heatAtom (x z) : Conv.Space) := by
    filter_upwards [Lp.coeFn_smul (g z) (heatAtom (x z)),
      Conv.atom_ae 1 (x z).1.toNNReal (x z).2] with y h1 h2
    rw [h1,Pi.smul_apply]
    change _ = g z * Conv.atom 1 (x z).1.toNNReal (x z).2 y
    rw [h2]
    simp only [V,K,tau,Real.coe_toNNReal',NNReal.coe_one,neg_zero,zero_mul,Real.exp_zero,one_mul]
    split_ifs <;> grind
  have h := Parametric.integral_ae (mix_int hx hg) hv he
  filter_upwards [ae_mono slab_le h,slab_interior] with y hy ht
  refine hy.symm.trans ?_
  simp only [V,ht.2,ite_true]

theorem mix_pair (hx : Measurable x) (hm : Measurable g) (hg : Integrable g μ)
    (hv : Measurable v) (hb : ∀ y, ‖v y‖ ≤ 1) :
    Integrable (fun y => mix μ x g y * v y) slab ∧
    (∫ y, mix μ x g y * v y ∂slab) = ∫ z, g z * J 0 v (x z) ∂μ := by
  have hme : Measurable (fun p : T × Plane => g p.1 * K 0 (x p.1) p.2) :=
    (hm.comp measurable_fst).mul ((K_meas 0).comp ((hx.comp measurable_fst).prodMk measurable_snd))
  have h : Integrable (fun p : T × Plane => g p.1 * K 0 (x p.1) p.2) (μ.prod slab) := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (K_int 0 (x z)).const_mul (g z),?_⟩
    simp only [norm_mul,Real.norm_of_nonneg (K_nn _ _ _),integral_const_mul]
    have hmk : Measurable (fun z => ∫ y, K 0 (x z) y ∂slab) :=
      ((K_meas 0).stronglyMeasurable.integral_prod_right' (ν := slab)).measurable.comp hx
    refine hg.norm.mul_bdd (c := 1) hmk.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (Real.norm_of_nonneg (integral_nonneg (K_nn 0 (x z)))).trans_le (K_le le_rfl _)
  have hi : Integrable (fun p : T × Plane => g p.1 * K 0 (x p.1) p.2 * v p.2) (μ.prod slab) :=
    h.mul_bdd (hv.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hb p.2)
  have he : (fun y => mix μ x g y * v y) =ᵐ[slab]
      (fun y => ∫ z, g z * K 0 (x z) y * v y ∂μ) := by
    filter_upwards [mix_repr hx hm hg] with y hy
    rw [hy,integral_mul_const]
  refine ⟨hi.integral_prod_right.congr he.symm,?_⟩
  rw [integral_congr_ae he,← integral_integral_swap (f := fun z y =>
    g z * K 0 (x z) y * v y) hi]
  simp only [J,mul_assoc,integral_const_mul]

variable {N : Measure Point} [SigmaFinite N] {u b : Field} {r : ℝ} {k : ℕ}

def atZero (z : ℝ) : Plane := (0,z)

theorem pair_equation {ξ : FiniteMeasure ℝ} (hg : Measurable b) (hi : Integrable b slab)
    (hn : Integrable (lift k b) N)
    (he : (Conv.init 1 ξ + (mix N xy (lift k b) - r • mix slab id b) : Conv.Space) =ᵐ[slab] u)
    (hv : Measurable v) (hb : ∀ y, ‖v y‖ ≤ 1) :
    Integrable (fun y => u y * v y) slab ∧
    (∫ y, u y * v y ∂slab) =
      (∫ z, J 0 v (atZero z) ∂(ξ : Measure ℝ)) +
      ((∫ z, lift k b z * J 0 v (xy z) ∂N) - r * ∫ z, b z * J 0 v z ∂slab) := by
  have h0 : mix (ξ : Measure ℝ) atZero (fun _ => 1) = Conv.init 1 ξ := by
    simp [mix,heatAtom,atZero,Conv.init]
  obtain ⟨h1,e1⟩ := mix_pair (x := atZero) (μ := (ξ : Measure ℝ)) (g := fun _ => 1)
    (measurable_const.prodMk measurable_id) measurable_const (integrable_const _) hv hb
  simp only [h0,one_mul] at h1 e1
  obtain ⟨h2,e2⟩ := mix_pair xy_meas (lift_meas k hg) hn hv hb
  obtain ⟨h3,e3⟩ := mix_pair measurable_id hg hi hv hb
  have hw : (fun y => u y * v y) =ᵐ[slab] fun y =>
      Conv.init 1 ξ y * v y + (mix N xy (lift k b) y * v y - r * (mix slab id b y * v y)) := by
    filter_upwards [he,ae_mono slab_le (Lp.coeFn_add (Conv.init 1 ξ)
      (mix N xy (lift k b) - r • mix slab id b)),
      ae_mono slab_le (Lp.coeFn_sub (mix N xy (lift k b)) (r • mix slab id b)),
      ae_mono slab_le (Lp.coeFn_smul r (mix slab id b))] with y hu ha hs hr
    rw [← hu,ha,Pi.add_apply,hs,Pi.sub_apply,hr,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨(h1.add (h2.sub (h3.const_mul r))).congr hw.symm,?_⟩
  have hi' : Integrable (fun y => mix N xy (lift k b) y * v y -
      r * (mix slab id b y * v y)) slab := h2.sub (h3.const_mul r)
  rw [integral_congr_ae hw,integral_add h1 hi',
    integral_sub h2 (h3.const_mul r),integral_const_mul,e1,e2,e3]
  rfl

end Unified.Local20.Band

#check Unified.Local20.Band.pair_equation
#print axioms Unified.Local20.Band.mix_repr
#print axioms Unified.Local20.Band.mix_pair
#print axioms Unified.Local20.Band.pair_equation

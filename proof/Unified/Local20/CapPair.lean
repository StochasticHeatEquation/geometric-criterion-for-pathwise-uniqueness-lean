import Unified.Local20.CapJump

/-! Nonnegative initial, density and measure inputs against a signed
backward test whose undamped potential is nonnegative. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

def Input (W : Conv.Space) : Prop :=
  ∀ ⦃v : Field⦄, Measurable v → (∀ y, ‖v y‖ ≤ 1) → (∀ y, 0 ≤ J 0 v y) →
    Integrable (fun y => W y * v y) slab ∧ 0 ≤ ∫ y, W y * v y ∂slab

theorem mix_input {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {x : T → Plane} {g : T → ℝ} (hx : Measurable x) (hm : Measurable g)
    (hg : Integrable g μ) (hp : ∀ᵐ z ∂μ, 0 ≤ g z) : Input (mix μ x g) := by
  intro v hv hb hj
  obtain ⟨hi,he⟩ := mix_pair hx hm hg hv hb
  refine ⟨hi,he.symm ▸ ?_⟩
  exact integral_nonneg_of_ae (hp.mono fun z h => mul_nonneg h (hj (x z)))

theorem initial (ξ : FiniteMeasure ℝ) : Input (Conv.init 1 ξ) := by
  have he : mix (ξ : Measure ℝ) atZero (fun _ => 1) = Conv.init 1 ξ := by
    simp [mix,heatAtom,atZero,Conv.init]
  rw [← he]
  exact mix_input (μ := (ξ : Measure ℝ)) (x := atZero) (g := fun _ => 1) (measurable_const.prodMk measurable_id) measurable_const (integrable_const _)
    (ae_of_all _ fun _ => zero_le_one)

theorem density {q : Field} (hm : Measurable q) (hi : Integrable q slab)
    (hp : ∀ᵐ y ∂slab, 0 ≤ q y) : Input (mix slab id q) :=
  mix_input measurable_id hm hi hp

theorem add_input {U W : Conv.Space} (hu : Input U) (hw : Input W) : Input (U + W) := by
  intro v hv hb hj
  obtain ⟨hi,hp⟩ := hu hv hb hj
  obtain ⟨hi',hp'⟩ := hw hv hb hj
  have he : (fun y => (U + W : Conv.Space) y * v y) =ᵐ[slab]
      fun y => U y * v y + W y * v y := by
    filter_upwards [ae_mono slab_le (Lp.coeFn_add U W)] with y hy
    rw [hy,Pi.add_apply,add_mul]
  refine ⟨(hi.add hi').congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hi hi']
  exact add_nonneg hp hp'

variable {N : Measure Point} [SigmaFinite N] {W : Conv.Space} {u b v : Field}
  {k : Cut} {a : Index}

def potential (a : Index) (M : ℝ) (g : Field) : Conv.Space :=
  tail a M • mix slab id g

/-- The compensated finite band and the omitted tail are charged once each. -/
theorem normalize (a : Index) (k : Cut) (g : Field) (V : Conv.Space) :
    V - rate a k • mix slab id g - potential a k.hi g =
      V - tail a k.lo • mix slab id g := by
  rw [potential,← sub_add_eq_sub_sub,← add_smul,split_tail]

theorem pair (hw : Input W) (hg : Measurable b) (hi : Integrable b slab)
    (hn : Integrable (lift k b) N)
    (he : (W + (mix N xy (lift k b) - rate a k • mix slab id b -
        potential a k.hi b) : Conv.Space) =ᵐ[slab] u)
    (hv : Measurable v) (hb : ∀ y, ‖v y‖ ≤ 1) (hj : ∀ y, 0 ≤ J 0 v y) :
    Integrable (fun y => u y * v y) slab ∧
    (∫ z, lift k b z * J 0 v (xy z) ∂N) - tail a k.lo * (∫ z, b z * J 0 v z ∂slab)
      ≤ ∫ y, u y * v y ∂slab := by
  rw [normalize] at he
  obtain ⟨h1,e1⟩ := hw hv hb hj
  obtain ⟨h2,e2⟩ := mix_pair xy_meas (lift_meas k hg) hn hv hb
  obtain ⟨h3,e3⟩ := mix_pair measurable_id hg hi hv hb
  let r := tail a k.lo
  have hvv : (fun y => u y * v y) =ᵐ[slab] fun y =>
      W y * v y + (mix N xy (lift k b) y * v y - r * (mix slab id b y * v y)) := by
    filter_upwards [he,ae_mono slab_le (Lp.coeFn_add W
      (mix N xy (lift k b) - r • mix slab id b)),
      ae_mono slab_le (Lp.coeFn_sub (mix N xy (lift k b)) (r • mix slab id b)),
      ae_mono slab_le (Lp.coeFn_smul r (mix slab id b))] with y hu ha hs hr
    unfold r at *
    rw [← hu,ha,Pi.add_apply,hs,Pi.sub_apply,hr,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨(h1.add (h2.sub (h3.const_mul r))).congr hvv.symm,?_⟩
  have hi' : Integrable (fun y => mix N xy (lift k b) y * v y -
      r * (mix slab id b y * v y)) slab := h2.sub (h3.const_mul r)
  rw [integral_congr_ae hvv,integral_add h1 hi',
    integral_sub h2 (h3.const_mul r),integral_const_mul,e2,e3]
  exact le_add_of_nonneg_left e1

end Unified.Local20.Cap

import Unified.Laplace30.OrderCut
import Unified.Theory13.Comparison
import Unified.Laplace30.OrderChain
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! lattice-dual-proof after the finite-system comparison. All expectations
of the dual use one canonical family with the same f, T and lattice model.
No convergence or order hypotheses on the transforms are needed. -/

open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Source.Lift
open SHEUnified.R3
open scoped Interval
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice

abbrev Profile := ℤ → ℝ
def cone (D : Finset ℤ) : Set Profile := {x | ∀ i ∈ D, 0 ≤ x i}
variable {D : Finset ℤ} {ξ α γ l : ℝ} {κ : Measure ℝ} {T : ℝ≥0}

def Conditions (D : Finset ℤ) (G : Profile → ℝ) : Prop :=
  ConvexOn ℝ (cone D) G ∧ ∀ x ∈ cone D, ∀ y ∈ cone D, G x * G y ≤ G (x+y)

theorem cone_convex (D : Finset ℤ) : Convex ℝ (cone D) := by
  intro x hx y hy a b ha hb _ i hi
  exact add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))

theorem transform_convex (L : Model D) {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → Profile}
    (hm : Measurable Y) (hp : ∀ ω i, 0 ≤ Y ω i) :
    ConvexOn ℝ (cone D) (fun x => ∫ ω, laplace L x (Y ω) ∂Q) := by
  refine ⟨cone_convex D,?_⟩
  intro x hx y hy a b ha hb hab
  have hi (z) (hz : z ∈ cone D) : Integrable (fun ω => laplace L z (Y ω)) Q :=
    (laplace_memLp L hm hp hz).integrable (by norm_num)
  have hz := cone_convex D hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b)]
  refine integral_mono (hi _ hz) (((hi x hx).const_mul a).add ((hi y hy).const_mul b))
    (fun ω => ?_)
  have he : -L.l * (∑ i ∈ D, (a • x + b • y) i * Y ω i) =
      a * (-L.l * ∑ i ∈ D, x i * Y ω i) + b * (-L.l * ∑ i ∈ D, y i * Y ω i) := by
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [laplace, he]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

theorem conditions_limit {G : ℕ → Profile → ℝ} {H : Profile → ℝ}
    (h : ∀ n, Conditions D (G n))
    (ht : ∀ x ∈ cone D, Tendsto (fun n => G n x) atTop (𝓝 (H x))) :
    Conditions D H := by
  refine ⟨⟨cone_convex D,?_⟩,?_⟩
  · intro x hx y hy a b ha hb hab
    exact le_of_tendsto_of_tendsto' (ht _ (cone_convex D hx hy ha hb hab))
      (((ht x hx).const_mul a).add ((ht y hy).const_mul b))
      (fun n => (h n).1.2 hx hy ha hb hab)
  · intro x hx y hy
    exact le_of_tendsto_of_tendsto' ((ht _ hx).mul (ht _ hy))
      (ht (x+y) (fun i hi => add_nonneg (hx i hi) (hy i hi))) (fun n => (h n).2 x hx y hy)

theorem power_exp_bound (hl : 0 < l) (ha : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t^α * exp (-l*t) ≤ B := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α l hl).eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 ((max R 0)^α),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro t ht
  rcases le_total R t with h | h
  · exact (hR t h).le.trans (le_max_left ..)
  · refine (mul_le_of_le_one_right (Real.rpow_nonneg ht α)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) ht))).trans ?_
    exact (Real.rpow_le_rpow ht (h.trans (le_max_left ..)) ha.le).trans (le_max_right ..)

def meshRemainder (L : Model D) (ξ γ : ℝ) (u w : Profile) :=
  L.l * laplace L u w * ∑ i ∈ D, L.e i * (w i)^L.α *
    (Unified.Laplace30.rate ξ L.α γ (u i) - ∫ z in Ici L.ε, psi (u i) z ∂L.κ)

theorem remainder_upper (L : Model D) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ x : ℝ, 0 ≤ x →
      Unified.Laplace30.rate ξ L.α γ x - (∫ z in Ici L.ε, psi x z ∂L.κ) ≤ δ*x^L.α)
    {u w : Profile} (hu : u ∈ cone D) (hw : w ∈ cone D) :
    meshRemainder L ξ γ u w ≤ L.l * (D.card * (δ * B)) := by
  unfold meshRemainder
  rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ L.hl.le
  rw [show (D.card : ℝ) * (δ * B) = ∑ _i ∈ D, δ * B by
    rw [Finset.sum_const, nsmul_eq_mul] ]
  refine Finset.sum_le_sum fun i hi => ?_
  have hwi := hw i hi
  have hui := hu i hi
  have he : 0 < laplace L u w := exp_pos _
  rcases L.binary i hi with h | h
  · rw [h,zero_mul,zero_mul,mul_zero]
    exact (mul_pos hδ hB).le
  rw [h,one_mul]
  have hsingle : u i * w i ≤ ∑ j ∈ D, u j * w j :=
    Finset.single_le_sum (f := fun j => u j * w j) (fun j hj => mul_nonneg (hu j hj) (hw j hj)) hi
  have hex : laplace L u w ≤ exp (-L.l*(u i*w i)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsingle (neg_nonpos.mpr L.hl.le))
  calc
    _ ≤ laplace L u w * (w i ^ L.α * (δ * u i ^ L.α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hr _ hui) (Real.rpow_nonneg hwi _)) he.le
    _ = δ * ((u i*w i)^L.α * laplace L u w) := by rw [Real.mul_rpow hui hwi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg (mul_nonneg hui hwi) _)).trans
        (hb _ (mul_nonneg hui hwi))) hδ.le

def dualValue (L : Model D) (T : ℝ≥0) (f : Start D)
    (V : Start D → ChainField (Outcome D (endless L))) (x : Profile) :=
  ∫ ω, laplace L x (V f (T,ω)) ∂prob D (endless L)

def model (h : Represents κ ξ α γ) (hl : 0 < l) (ha : 1 < α)
    (e : ℤ → ℝ) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (n : ℕ) : Model D :=
  ⟨l,cutoff n,α,hl,cutoff_pos n,ha,e,he,κ,h.above (cutoff_pos n)⟩


abbrev Space (L : Model D) := Outcome D (endless L)
abbrev Q (L : Model D) := prob D (endless L)
abbrev Family (L : Model D) := Start D → ChainField (Space L)
abbrev Strong (L : Model D) (V W : Family L) :=
  StrongFamily L (Q L)
    (usual (Q L) (recorded (projection_preserving D (endless L)).measurable))
    (driver (projection D (endless L))) V W

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual forward observable, on the input space of the finite equations.
Only the values in D enter. Real time is the convention of Theory13. -/
def forward (P : Measure Ω) (D : Finset ℤ) (l : ℝ) (T : ℝ≥0)
    (X : Profile → ℝ → Ω → Profile) (f x : Profile) :=
  ∫ ω, Theory13.laplace D l (X x T ω) f ∂P

def defect (L : Model D) (ξ γ : ℝ) :=
  Theory13.defect D L.l L.α L.e (Theory13.exponent ξ γ L.α)
    (Theory13.truncated L.κ L.ε)

theorem defect_eq (L : Model D) (ξ γ : ℝ) (u w : Profile) :
    defect L ξ γ u w = meshRemainder L ξ γ u w := by
  unfold defect Theory13.defect Theory13.laplace meshRemainder laplace
  rw [neg_mul]
  rfl

/-- This is just the identity of lattice-cutoff-comparison on independent
coordinates. No error estimate, sign, occupied law, moment or limit is supplied. -/
def Comparison (P : Measure Ω) (L : Model D) (ξ γ : ℝ) (T : ℝ≥0)
    (X : Profile → ℝ → Ω → Profile) (f : Start D) : Prop :=
  ∀ (V W : Family L), Strong L V W → ∀ x ∈ cone D,
    forward P D L.l T X f.val x -
      (∫ η, Theory13.laplace D L.l x (V f (T,η)) ∂Q L) =
      ∫ t in (0:ℝ)..(T:ℝ), ∫ z, defect L ξ γ (X x t z.1)
        (V f (((T:ℝ)-t).toNNReal,z.2)) ∂P.prod (Q L)

omit [IsProbabilityMeasure P] in
/-- The two generators use different spellings of minus. -/
theorem compare_dualValue {L : Model D} {X : Profile → ℝ → Ω → Profile}
    {f : Start D} (c : Comparison P L ξ γ T X f)
    {V W : Family L} (h : Strong L V W) {x : Profile} (hx : x ∈ cone D) :
    forward P D L.l T X f.val x - dualValue L T f V x =
      ∫ t in (0:ℝ)..(T:ℝ), ∫ z, defect L ξ γ (X x t z.1)
        (V f (((T:ℝ)-t).toNNReal,z.2)) ∂P.prod (Q L) := by
  simpa only [dualValue,Theory13.laplace,laplace,neg_mul,Q] using c V W h x hx

theorem defect_nonneg (L : Model D)
    (hr : ∀ r : ℝ, 0 ≤ r → 0 ≤ Unified.Laplace30.rate ξ L.α γ r -
      ∫ z in Ici L.ε, psi r z ∂L.κ)
    {u w : Profile} (hu : u ∈ cone D) (hw : w ∈ cone D) :
    0 ≤ defect L ξ γ u w := by
  rw [defect_eq]
  refine mul_nonneg (mul_nonneg L.hl.le (exp_pos _).le) ?_
  refine Finset.sum_nonneg fun i hi => ?_
  have hb : 0 ≤ L.e i := by rcases L.binary i hi with h | h <;> simp [h]
  exact mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (hw i hi) _)) (hr _ (hu i hi))

theorem error_bound {L : Model D} {X : Profile → ℝ → Ω → Profile}
    {f : Start D} (c : Comparison P L ξ γ T X f)
    {V W : Family L} (h : Strong L V W) {x : Profile} (hx : x ∈ cone D)
    (hp : ∀ t ∈ Icc (0:ℝ) (T:ℝ), ∀ᵐ ω ∂P, X x t ω ∈ cone D)
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ r : ℝ, 0 ≤ r →
      0 ≤ Unified.Laplace30.rate ξ L.α γ r - (∫ z in Ici L.ε, psi r z ∂L.κ) ∧
      Unified.Laplace30.rate ξ L.α γ r - (∫ z in Ici L.ε, psi r z ∂L.κ) ≤ δ*r^L.α) :
    dist (dualValue L T f V x) (forward P D L.l T X f.val x) ≤
      L.l * (D.card * (δ * B)) * (T:ℝ) := by
  rw [Real.dist_eq, abs_sub_comm, compare_dualValue c h hx, ← Real.norm_eq_abs]
  have len : |(T:ℝ)-0| = (T:ℝ) := by rw [sub_zero,abs_of_nonneg T.coe_nonneg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := L.l * (D.card * (δ * B))) ?_).trans_eq (by rw [len])
  intro t ht
  rw [Set.uIoc_of_le T.coe_nonneg] at ht
  refine (norm_integral_le_of_norm_le_const (C := L.l * (D.card * (δ * B))) ?_).trans_eq
    (by simp [Measure.real])
  have hz := (Measure.quasiMeasurePreserving_fst (ν := Q L)).ae (hp t ⟨ht.1.le,ht.2⟩)
  filter_upwards [hz] with z hu
  have hw : V f (((T:ℝ)-t).toNNReal,z.2) ∈ cone D :=
    fun i _ => (h.nonnegative f _ i).1
  rw [Real.norm_of_nonneg (defect_nonneg (ξ:=ξ) (γ:=γ) L
    (fun r h0 => (hr _ h0).1) hu hw),defect_eq]
  exact remainder_upper (ξ:=ξ) (γ:=γ) L hδ hB hb (fun r h0 => (hr r h0).2) hu hw

/-- An independent, canonical dual exists for each cutoff. This result has
no premise about a forward evolution. -/
theorem canonical_transform (L : Model D) (hT : 0 < T) (f : Start D) :
    ∃ V W : Family L, Strong L V W ∧ Conditions D (dualValue L T f V) := by
  obtain ⟨V,W,h⟩ := (canonical_killed_family L).2.2.2.2.2
  have hm : Measurable (fun ω => V f (T,ω)) :=
    (h.adapted f T).mono (Filtration.le _ T) le_rfl
  have hp (ω) (i) := (h.nonnegative f (T,ω) i).1
  refine ⟨V,W,h,transform_convex (Q := Q L) L hm hp,?_⟩
  exact fun x hx y hy => completed_family_product L hT f h hx hy

/-- The exact finite-start conclusion. The only forward inputs are
nonnegativity and the actual cutoff comparison on the independent product. -/
theorem lattice_dual_proof (hl : 0 < l) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hu : γ < 1) (ht : 0 < T)
    (e : Profile) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (f : Start D) (X : Profile → ℝ → Ω → Profile)
    (hp : ∀ x ∈ cone D, ∀ t ∈ Icc (0:ℝ) (T:ℝ), ∀ᵐ ω ∂P, X x t ω ∈ cone D)
    (hc : ∀ n : ℕ, Comparison P
      (model (represents_kappa hξ ha ha' hg hu) hl ha e he n) ξ γ T X f) :
    Conditions D (forward P D l T X f.val) := by
  have hκ := represents_kappa hξ ha ha' hg hu
  let L := model hκ hl ha e he
  choose V W hv hcond using fun n => canonical_transform (L n) ht f
  refine conditions_limit (G := fun n => dualValue (L n) T f (V n)) hcond ?_
  intro x hx
  have ha0 : 0 < α := zero_lt_one.trans ha
  have hg0 := lt_of_lt_of_le (by positivity : 0 < 1/α) hg
  obtain ⟨B,hB,hb⟩ := power_exp_bound hl ha0
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let A := (T:ℝ) * l * D.card * B
  have hA : 0 ≤ A := by unfold A; positivity
  let δ := η / (A+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : l * (D.card * (δ * B)) * (T:ℝ) < η := by
    have hlt : δ * (A+1) = η := div_mul_cancel₀ _ (by positivity)
    calc
      _ = δ*A := by unfold A; ring
      _ < _ := by nlinarith
  filter_upwards [hκ.uniform_remainder hξ ha ha' hg0 hu hδ] with n hn
  exact (error_bound (L := L n) (hc n) (hv n) hx (hp x hx) hδ hB hb hn).trans_lt hsmall

end Unified.Laplace30.DualOrder.Lattice

import Unified.Laplace30.Cutoff
import Unified.Laplace30.ChainProduct
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! lattice-dual-proof after the finite-system comparison. All expectations
of the dual use one canonical family with the same f, T and lattice model.
No convergence or order hypotheses on the transforms are needed. -/

open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14 Unified.Theory14.Dual Unified.Theory14.Source.Lift
open SHEUnified.R3
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Lattice

abbrev Profile := ℤ → ℝ
def cone (D : Finset ℤ) : Set Profile := {x | ∀ i ∈ D, 0 ≤ x i}
def forward (D : Finset ℤ) (l : ℝ) (f : Profile) (P : Profile → Measure Profile)
    (x : Profile) := ∫ u, exp (-l * ∑ i ∈ D, u i * f i) ∂P x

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

def remainder (L : Model D) (ξ γ : ℝ) (u w : Profile) :=
  L.l * laplace L u w * ∑ i ∈ D, L.e i * (w i)^L.α *
    (Unified.Laplace30.rate ξ L.α γ (u i) - ∫ z in Ici L.ε, psi (u i) z ∂L.κ)

theorem remainder_upper (L : Model D) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ t : ℝ, 0 ≤ t → t^L.α * exp (-L.l*t) ≤ B)
    (hr : ∀ x : ℝ, 0 ≤ x →
      Unified.Laplace30.rate ξ L.α γ x - (∫ z in Ici L.ε, psi x z ∂L.κ) ≤ δ*x^L.α)
    {u w : Profile} (hu : u ∈ cone D) (hw : w ∈ cone D) :
    remainder L ξ γ u w ≤ L.l * (D.card * (δ * B)) := by
  unfold remainder
  rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ L.hl.le
  rw [show (D.card : ℝ) * (δ * B) = ∑ _i ∈ D, δ * B by
    rw [Finset.sum_const, nsmul_eq_mul]]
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

/-- L22 interface. π₁ is the occupation law of (X_s,V_{T-s}) integrated
against ds on [0,T]. The raw identity is needed, without a smallness bound. -/
def Compared (L : Model D) (ξ γ : ℝ) (T : ℝ≥0) (f : Start D)
    (P : Profile → Measure Profile) : Prop :=
  ∀ (V W : Start D → ChainField (Outcome D (endless L))),
    StrongFamily L (prob D (endless L))
      (usual (prob D (endless L)) (recorded (projection_preserving D (endless L)).measurable))
      (driver (projection D (endless L))) V W →
    ∀ x ∈ cone D, ∃ π₁ : Measure (Profile × Profile), IsFiniteMeasure π₁ ∧ π₁.real univ = T ∧
      (∀ᵐ p ∂π₁, p.1 ∈ cone D ∧ p.2 ∈ cone D) ∧
      Integrable (fun p => remainder L ξ γ p.1 p.2) π₁ ∧
      forward D L.l f.val P x - dualValue L T f V x =
        ∫ p, remainder L ξ γ p.1 p.2 ∂π₁

def model (h : Represents κ ξ α γ) (hl : 0 < l) (ha : 1 < α)
    (e : ℤ → ℝ) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1) (n : ℕ) : Model D :=
  ⟨l,cutoff n,α,hl,cutoff_pos n,ha,e,he,κ,h.above (cutoff_pos n)⟩

theorem lattice_dual_of_cutoff (hl : 0 < l) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hu : γ < 1) (ht : 0 < T)
    (e : ℤ → ℝ) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (f : Start D) (P : Profile → Measure Profile)
    (hc : ∀ n : ℕ,
      Compared (model (represents_kappa hξ ha ha' hg hu) hl ha e he n) ξ γ T f P) :
    Conditions D (forward D l f.val P) := by
  have hκ := represents_kappa hξ ha ha' hg hu
  let L := model hκ hl ha e he
  have hchain (n : ℕ) : ∃ V W : Start D → ChainField (Outcome D (endless (L n))),
      StrongFamily (L n) (prob D (endless (L n)))
        (usual (prob D (endless (L n))) (recorded
          (projection_preserving D (endless (L n))).measurable))
        (driver (projection D (endless (L n)))) V W :=
    (canonical_killed_family (L n)).2.2.2.2.2
  choose V W hV using hchain
  let G := fun n => dualValue (L n) T f (V n)
  have hcond (n : ℕ) : Conditions D (G n) := by
    refine ⟨transform_convex (L n) (((hV n).adapted f T).mono
      (Filtration.le _ T) le_rfl) (fun ω i => ((hV n).nonnegative f (T,ω) i).1),?_⟩
    exact fun x hx y hy => completed_family_product (L n) ht f (hV n) hx hy
  refine conditions_limit hcond ?_
  intro x hx
  have ha0 : 0 < α := by linarith
  have hg0 := lt_of_lt_of_le (by positivity : 0 < 1/α) hg
  obtain ⟨B,hB,hb⟩ := power_exp_bound hl ha0
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let A := (T:ℝ) * l * D.card * B
  have hA : 0 ≤ A := by unfold A; positivity
  let δ := η / (A+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : (T:ℝ) * (l * (D.card * (δ * B))) < η := by
    have hlt : δ * (A+1) = η := div_mul_cancel₀ _ (by positivity)
    calc
      _ = δ*A := by unfold A; ring
      _ < _ := by nlinarith
  filter_upwards [hκ.uniform_remainder hξ ha ha' hg0 hu hδ] with n hn
  obtain ⟨π₁,hfin,hm,hp,hi,heq⟩ := hc n (V n) (W n) (hV n) x hx
  letI := hfin
  have hsgn : 0 ≤ ∫ p, remainder (L n) ξ γ p.1 p.2 ∂π₁ := by
    apply integral_nonneg_of_ae
    filter_upwards [hp] with p hpos
    refine mul_nonneg (mul_nonneg hl.le (exp_pos _).le) ?_
    refine Finset.sum_nonneg fun i hmem => ?_
    have hbinary : 0 ≤ e i := by rcases he i hmem with h | h <;> simp [h]
    exact mul_nonneg (mul_nonneg hbinary (Real.rpow_nonneg (hpos.2 i hmem) _))
      (hn (p.1 i) (hpos.1 i hmem)).1
  change dist (dualValue (L n) T f (V n) x) (forward D (L n).l f.val P x) < η
  rw [Real.dist_eq, abs_sub_comm, heq, abs_of_nonneg hsgn]
  have hbound : ∀ᵐ p ∂π₁, remainder (L n) ξ γ p.1 p.2 ≤ l * (D.card * (δ * B)) := by
    filter_upwards [hp] with p hpos
    exact remainder_upper (L n) hδ hB hb (fun u hu' => (hn u hu').2) hpos.1 hpos.2
  refine lt_of_le_of_lt (integral_mono_ae hi (integrable_const _) hbound) ?_
  rw [integral_const, smul_eq_mul,hm]
  exact hsmall

end Unified.Laplace30.Lattice

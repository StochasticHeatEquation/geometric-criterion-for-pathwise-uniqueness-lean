import Unified.DotTakeover.BoxReturnOriginal
import Unified.Local17.PhysicalHit

/-!
Identification of the exponent in the return bound.  We compare the
weighted iterates of the kernel killed at zero with the actual full
semigroup at b^n.  The eigenrelation and wider bound are conditional
inputs.  There is no assertion of a strict bound on the spectral radius.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v
variable {K : Law} {α γ ρ b : ℝ} {F : FM → ℝ}

theorem full_powers (a : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    (act (full K (powerIndex α γ) b))^[n] wide =
      readQ K focus (powerIndex α γ) (b^n) wide := by
  have init (μ) := ((actual_states a).2.1 μ).1
  rcases hb.2.lt_or_eq with lt|eq
  · exact wide_powers ⟨hb.1,lt⟩ init (heat_of_actual a)
      (SHEUnified.ZoomAccess.scaleFromLaw a (actual_scaling a)) n
  subst b
  have id₁ : readQ K focus (powerIndex α γ) 1 wide = wide := by
    funext μ
    simp only [readQ,sub_self,Real.toNNReal_zero,init,focus_one]
    exact integral_dirac' wide μ wide_meas.stronglyMeasurable
  rw [one_pow,id₁]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    exact (funext (full_read wide_meas _)).trans id₁

theorem killed_powers (a : actualLaw.{v} K α γ) (hb : b ∈ Ioc (0:ℝ) 1)
    (n : ℕ) (x : Physical.State) :
    (act (transition K (powerIndex α γ) b))^[n] Physical.V x =
      act (full K (powerIndex α γ) (b^n)) wide x.val := by
  have h := full_iterate hb.1 (heat_of_actual a b hb 0) (powerIndex α γ) n
  rw [restore_V,full_powers a hb] at h
  rw [full_read wide_meas,h,restoreZero_val]

/-- The same constant works for every iterate and every zoom ratio. -/
theorem growth_bounds (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      (b^ρ)^n ≤ growth (transition K (powerIndex α γ) b) n ∧
      growth (transition K (powerIndex α γ) b) n ≤ C * (b^ρ)^n := by
  let _ : Nonempty Physical.State := inhabited_state
  obtain ⟨B,hB,h⟩ := main_read (wider_read a s.wider)
  refine ⟨1+B,by positivity,fun b hb n => ?_⟩
  let P := transition K (powerIndex α γ) b
  let f := (act P)^[n] Physical.V
  let p := (b^ρ)^n
  have hp : 0 < p := pow_pos (Real.rpow_pos_of_pos hb.1 _) _
  have hn : b^n ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2⟩
  have ep : (b^n)^ρ = p := by
    rw [← Real.rpow_natCast_mul hb.1.le,mul_comm,Real.rpow_mul_natCast hb.1.le]
  have hv : ∀ x, 0 < Physical.V x := weight_pos yp zn (1/4) 8
  have cp (x : Physical.State) : p * F x.val ≤ f x ∧ f x ≤ B * p * Physical.V x := by
    obtain ⟨iv,up⟩ := h _ hn x.val
    obtain ⟨ie,eq⟩ := s.eigenRead a _ hn x.val
    rw [ep] at up eq
    have vx : Physical.V x = wide x.val := weight_formula x
    unfold f P
    rw [killed_powers a hb,vx,← eq]
    exact ⟨integral_mono ie iv (fun y => (s.bounds y).2),up⟩
  have hi (x : Physical.State) : |f x| / Physical.V x ≤ B * p := by
    have nn := (mul_nonneg hp.le (s.nonneg x.val)).trans (cp x).1
    rw [abs_of_nonneg nn]
    exact (div_le_iff₀ (hv x)).mpr (cp x).2
  have norm : HasWeightedNorm Physical.V f (growth P n) := by
    apply isLUB_ciSup
    refine ⟨B*p,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hi x
  have lower : 1 ≤ growth P n / p := by
    apply s.norm.2
    rintro _ ⟨x,rfl⟩
    change |F x.val| / Physical.V x ≤ _
    rw [abs_of_nonneg (s.nonneg _),div_le_div_iff₀ (hv x) hp,mul_comm]
    exact (cp x).1.trans ((le_abs_self _).trans (norm.bound hv x))
  have upper : growth P n ≤ B*p := by
    apply norm.2
    rintro _ ⟨x,rfl⟩
    exact hi x
  exact ⟨(one_le_div hp).mp lower,upper.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le)⟩

/-- Conditional equality, including the identity scale b = 1. -/
theorem radius_of_witness (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (hb : b ∈ Ioc (0:ℝ) 1) :
    radiusLimit (transition K (powerIndex α γ) b) (b^ρ) ∧
      radius (transition K (powerIndex α γ) b) = b^ρ := by
  let P := transition K (powerIndex α γ) b
  have ht := heat_of_actual a b hb
  have sub : ∀ x, P x univ ≤ 1 := subprob (fun x => (ht x.val).1) _
  have iy : ∀ x, Integrable Y (P x) := fun x => (act_Y hb.1 x (ht x.val) _).1
  have iv : ∀ x, Integrable Physical.V (P x) :=
    integrable_weight my mz yp zn sub iy (p:=1/4) (by constructor <;> norm_num) 8
  obtain ⟨D,hD,main⟩ := main_read (wider_read a s.wider)
  have hp := Real.rpow_pos_of_pos hb.1 ρ
  have step (x) : act P Physical.V x ≤ D*b^ρ*Physical.V x := by
    have e := killed_powers a hb 1 x
    rw [pow_one,Function.iterate_one] at e
    rw [show act P Physical.V x = _ from e,show Physical.V x = wide x.val from weight_formula x]
    exact (main b hb x.val).2
  have lim : radiusLimit P (radius P) :=
    (growth_submultiplicative (mul_nonneg hD hp.le) iv step).tendsto_lim (growth_nonneg P)
  obtain ⟨C,hC,control⟩ := growth_bounds a s
  have upper : radius P ≤ b^ρ := (rootLimit_le (w:=growth P) hC hp.le
    (fun n => ⟨growth_nonneg P n,(control b hb n).2⟩) lim).2
  have lower : b^ρ ≤ radius P := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pn : (n:ℝ) ≠ 0 := by positivity
    have le := Real.rpow_le_rpow (pow_nonneg hp.le n) (control b hb n).1
      (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [← Real.rpow_natCast_mul hp.le,mul_inv_cancel₀ pn,Real.rpow_one] at le
    exact le
  have eq := le_antisymm upper lower
  exact ⟨eq ▸ lim,eq⟩

theorem exponent_of_witness (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (hb : b ∈ Ioo (0:ℝ) 1) :
    Real.log (radius (transition K (powerIndex α γ) b)) / Real.log b = ρ := by
  rw [(radius_of_witness a s ⟨hb.1,hb.2.le⟩).2,Real.log_rpow hb.1,
    mul_div_cancel_right₀ _ (Real.log_neg hb.1 hb.2).ne]

/-- A second witness of the same physical law cannot change the exponent. -/
theorem exponent_unique (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F)
    {σ : ℝ} {G : FM → ℝ} (t : SpectralClauses K (powerIndex α γ) σ G) :
    ρ = σ := by
  have h : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact (exponent_of_witness a s h).symm.trans (exponent_of_witness a t h)

/-- All return scales use exactly this same physical weighted radius. -/
theorem box_return_radius (a : actualLaw.{v} K α γ)
    (s : SpectralClauses K (powerIndex α γ) ρ F) (tail : Tail F)
    {A : ℝ} (hA : 0 < A) (ne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      radiusLimit (transition K (powerIndex α γ) b) (b^ρ) ∧
      radius (transition K (powerIndex α γ) b) = b^ρ ∧
      cA * b^ρ ≤ sInf ((fun μ => readQ K focus (powerIndex α γ) b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  obtain ⟨L,c,hL,hc,h⟩ := box_return_of_tail a s tail hA ne
  exact ⟨L,c,hL,hc,fun b hb => ⟨(radius_of_witness a s hb).1,(radius_of_witness a s hb).2,
    h b hb⟩⟩

end Unified.DotTakeover.BoxReturnOriginal

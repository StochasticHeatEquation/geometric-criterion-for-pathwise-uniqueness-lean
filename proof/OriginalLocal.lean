import VariationRead

/-! The variation-measurability hypothesis is eliminated. On the Gaussian
side it suffices to construct one positive unweighted deterministic-start
solution for each compactly supported cutoff on this W, with L¹ terminal norm. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {ι κ : Type*} [Countable ι] [Countable κ]
    {e : HilbertBasis ι ℝ Hilbert} {W : WhiteNoise P F}
    {σ : Ω → SignedMeasure ℝ} {b U R : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

theorem stable_initial {D : Stable.MarkedPRM a P F}
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P a.val R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M) :
    ∃ V Z, Tail.Pred F (readField V) ∧ FiniteWeighted P 2 V ∧
      Tail.Jump e D (driver (linearInput b V)) 0 1 univ Z ∧
      Mild P (signedStart σ) Z V ∧ Estimates P F σ U V R a.val (errorCost (stableCost a)) := by
  exact stable_local (variation_read (m := F 0) he) he hi hb pb iu ir pr hu j

theorem white_unique {X Y : Ω → Field} {N : ℝ≥0 → Ω → Hilbert} {S : Ω → Hilbert}
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (px : Tail.Pred F (readField X)) (py : Tail.Pred F (readField Y))
    (ix : FiniteWeighted P 2 X) (iy : FiniteWeighted P 2 Y)
    (k : WStep W e b X M) (l : WStep W e b Y N)
    (hx : Mild P S M X) (hy : Mild P S N Y) :
    ∀ᵐ ω ∂P, X ω =ᵐ[slab] Y ω := by
  have hs : Measurable[F 0] (S-S) := by
    rw [sub_self]
    exact measurable_const
  have hi : Integrable (S-S) P := by
    rw [sub_self]
    exact integrable_zero _ _ _
  have hh : P[normAt 2 (X-Y) | F 0] ≤ᵐ[P] 0 := by
    filter_upwards [white_stability hb px py ix iy k l hx hy hs hi] with ω hw
    simpa only [sub_self,Pi.zero_apply,norm_zero,mul_zero] using hw
  have hle := integral_mono_ae integrable_condExp (integrable_zero _ _ _) hh
  rw [integral_condExp (F.le 0)] at hle
  simp only [Pi.zero_apply,integral_zero] at hle
  have hd := finite_sub_pred px py ix iy
  have hnn (ω) : 0 ≤ normAt 2 (X-Y) ω := wNorm_nonneg _ _
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hd.integrable).mp
    (le_antisymm hle (integral_nonneg hnn))
  filter_upwards [he,hd.finite,hd.meas] with ω hw hf hm
  have h0 : eLpNorm' (weight • (X-Y) ω) 2 slab = 0 := by
    change (eLpNorm' (weight • (X-Y) ω) 2 slab).toReal = 0 at hw
    rw [← ENNReal.ofReal_toReal hf,hw,ENNReal.ofReal_zero]
  have heq := ae_eq_zero_of_eLpNorm'_eq_zero (by norm_num)
    (measurable_weight.smul hm).aestronglyMeasurable h0
  filter_upwards [heq,slab_time_ae] with z h1 h2
  change weight z * (X ω z - Y ω z) = 0 at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (weight_pos h2.2 z.2).ne')


def RawExist (W : WhiteNoise P F) (d : HilbertBasis κ ℝ Conv.Space)
    (b : Ω → Field) (pb : Tail.Pred F (readField b)) : Prop :=
  ∀ μ : FiniteMeasure ℝ, ∃ (Y : Ω → Field) (N : ℝ≥0 → Ω → Conv.Space)
    (py : Tail.Pred F (readField Y))
    (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (rawDriver (linearInput b Y)) ω ≠ ∞),
    Tail.Walsh W d (raw_pred (linear_pred pb py)) hf N ∧
    RawMild P (fun _ => Conv.init 1 μ) N Y ∧ Integrable (N 1) P ∧
    (∀ᵐ ω ∂P, Measurable (Y ω)) ∧ Positive P Y

variable (d : HilbertBasis κ ℝ Conv.Space)

theorem deterministic_of_raw (e : HilbertBasis ι ℝ Hilbert)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) (hr : RawExist W d b pb) :
    DeterministicSign W e b := by
  intro μ X M px ix j hx
  obtain ⟨Y,N,py,hf,hN,hY,hI,hm,hp⟩ := hr μ
  let S := fun _ : Ω => Conv.init 1 μ
  let Z := fun ω => restrictHeat ((S + N 1) ω)
  have hZ : Integrable Z P :=
    restrictHeat.integrable_comp ((integrable_const (Conv.init 1 μ)).add hI)
  have he : ∀ᵐ ω ∂P, Z ω =ᵐ[slab] weight • Y ω := by
    filter_upwards [hY] with ω hw
    filter_upwards [restrictHeat_ae ((S+N 1) ω),hw] with p hr' hs
    exact hr'.trans (congrArg (fun x => weight p * x) hs)
  have iy := weighted_of_rep hZ hm he
  have hq := linear_pred pb py
  have hg := linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iy
  obtain ⟨L,hL⟩ := Tail.walsh_exists e W (driver_pred hq) hg
  have hy : Mild P (start (fun _ => μ)) L Y := by
    filter_upwards [walsh_commute (p := hq) hN hL, he] with ω hw hz
    rw [← hw 1, start, ← map_add]
    exact hz
  have eq := white_unique hb px py ix iy j ⟨hq,hg,hL⟩ hx hy
  filter_upwards [eq,hp] with ω hw hω
  filter_upwards [hw,hω] with p he' hp'
  rwa [he']

theorem white_initial
    (he : ∀ A : Set ℝ, MeasurableSet A → Measurable[F 0] (fun ω => σ ω A))
    (hi : Integrable (fun ω => (σ ω).totalVariation.real univ) P)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (pb : Tail.Pred F (readField b)) (hc : ∀ n, RawExist W d (cut n b) (cut_pred n pb))
    (iu : FiniteWeighted P 2 U) (ir : FiniteWeighted P 2 R)
    (pr : Tail.Pred F (readField (forcing b U R)))
    (hu : Mild P (signedStart σ) M U)
    (j : Tail.Walsh W e (driver_pred pr)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu ir) M) :
    ∃ (V : Ω → Field) (Z : ℝ≥0 → Ω → Hilbert) (pv : Tail.Pred F (readField V))
      (iv : FiniteWeighted P 2 V),
      Tail.Walsh W e (driver_pred (linear_pred pb pv))
        (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) Z ∧
      Mild P (signedStart σ) Z V ∧
      Estimates P F σ U V R 2 (errorCost (Tail.gaussConst 1)) := by
  refine white_local (variation_read (m := F 0) he) he hi hb pb ?_ iu ir pr hu j
  exact fun n => deterministic_of_raw d e (cut_coeff n (threshold_pos _ _).le hb).1
    (cut_pred n pb) (hc n)

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.stable_initial
#print axioms Unified.Local20.DC30.stable_initial
#check Unified.Local20.DC30.white_unique
#print axioms Unified.Local20.DC30.white_unique
#check Unified.Local20.DC30.deterministic_of_raw
#print axioms Unified.Local20.DC30.deterministic_of_raw
#check Unified.Local20.DC30.white_initial
#print axioms Unified.Local20.DC30.white_initial

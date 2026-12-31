import Unified.Local20.BandInput

/-! Positivity for the given unweighted finite-band solution on the
original filtration. No L² moment in probability is required. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Band
open Unified.Stable
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : ℕ} {f : Ω → Field}
variable {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {ξ : Ω → FiniteMeasure ℝ} {b X : Ω → Field} {B R : ℝ}
    {Z : ℝ≥0 → Ω → Conv.Space}

theorem positive_meas (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b) (pb : Tail.Pred F (readField b))
    (p : Tail.Pred F (readField X)) (hu : ∀ᵐ ω ∂P, Measurable (X ω))
    (j : Tail.Jump d D (rawDriver (linearInput b X)) 0 1 (band k) Z)
    (u : Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z X) :
    Positive P X := by
  let c := rate a k * B + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg (rate_nonneg a k) hB) zero_lt_one
  let g := linearInput b X
  have pg : Tail.Pred F (readField g) := linear_pred pb p
  have hg : ∀ᵐ ω ∂P, Measurable (g ω) ∧ Integrable (g ω) slab := by
    filter_upwards [hb.meas,hb.bound,hs,hu,u.mem] with ω hm hbb hss hx hi
    exact ⟨hm.mul hx,(compact_mem hm hbb hss).integrable_mul hi⟩
  let v := fun w => fee c (g w)
  have pv : Tail.Pred F (readField v) := fee_pred c pg
  have hv : ∀ᵐ ω ∂P, Measurable (v ω) ∧ Integrable (v ω) slab :=
    hg.mono fun _ h => ⟨fee_meas _ h.1,fee_int hc.le h.1 h.2⟩
  let I := D.value (slice k v) 1
  have hI : Integrable I P ∧ (∫ ω, I ω ∂P) = 0 :=
    literal_center D k pv hv (fee_clock (a := a) hc.le hB hR hb hs hu u.mean)
  have ha : ∀ᵐ ω ∂P, 0 ≤ I ω ∧ (I ω = 0 → ∀ᵐ y ∂slab, 0 ≤ X ω y) := by
    filter_upwards [D.sigmaFinite_ae,hb.bound,hu,hg,u.mild,vector pg hg j,
      (literal D k pg hg).2,(literal D k pv hv).2] with ω hσ hbb hx hgw he hz hG hV
    have hbound : ∀ᵐ y ∂slab, 0 ≤ b ω y ∧ rate a k * b ω y ≤ c := by
      filter_upwards [hbb] with y hy
      exact ⟨hy.1,(mul_le_mul_of_nonneg_left hy.2 (rate_nonneg a k)).trans
        (le_add_of_nonneg_right zero_le_one)⟩
    rw [hz] at he
    unfold I
    rw [hV.2]
    exact sample hc hbound hx hgw.1 hgw.2 hG.1 hV.1 he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ha.mono fun _ h => h.1) hI.1).mp hI.2
  filter_upwards [ha,hzero] with ω h hw using h.2 hw

theorem positive (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b) (pb : Tail.Pred F (readField b))
    (p : Tail.Pred F (readField X))
    (j : Tail.Jump d D (rawDriver (linearInput b X)) 0 1 (band k) Z)
    (u : Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z X) :
    Positive P X := by
  let Y := fun (ω : Ω) (z : ℝ × ℝ) => readField X z.1.toNNReal ω z.2
  have hY : readField Y = readField X := by
    funext s ω y
    simp [Y,readField]
  have hZ : rawDriver (linearInput b Y) = rawDriver (linearInput b X) := by
    funext s ω y
    simp [rawDriver,linearInput,Y,readField]
  rw [← hZ] at j
  have q : Tail.Pred F (readField Y) := hY.symm ▸ p
  have hy (ω) : Y ω =ᵐ[slab] X ω := by
    filter_upwards [slab_time_ae] with z hz
    simp only [Y,readField,Real.coe_toNNReal _ hz.1,Prod.mk.eta]
  have hm : Measurable (Function.uncurry Y) := p.meas
  have hv : Unweighted P (fun ω => Conv.init 1 (ξ ω)) Z Y := by
    refine ⟨u.mild.mono fun ω h => h.trans (hy ω).symm,u.maximum,u.terminal,
      u.mem.mono fun ω h => h.ae_eq (hy ω).symm,?_⟩
    exact lt_of_eq_of_lt (lintegral_congr fun ω => eLpNorm_congr_ae (hy ω)) u.mean
  have h := positive_meas hB hR hb hs pb q
    (ae_of_all _ fun ω => hm.comp (measurable_const (a := ω) |>.prodMk measurable_id)) j hv
  filter_upwards [h] with ω hw
  filter_upwards [hw,hy ω] with y h1 h2 using h2 ▸ h1

theorem finite (D : MarkedPRM a P F) (d : HilbertBasis κ ℝ Conv.Space)
    (hB : 0 ≤ B) (hb : Coefficient P B b) (pb : Tail.Pred F (readField b)) :
    FinitePositive D d b ξ := by
  intro n k X p Z j u
  obtain ⟨hc,hs⟩ := cut_coeff n hB hb
  exact positive hB (Nat.cast_nonneg n) hc hs (cut_pred n pb) p j u

variable {ι : Type*} [Countable ι]

theorem compact_positive (e : HilbertBasis ι ℝ Hilbert)
    (D : MarkedPRM a P F) (d : HilbertBasis κ ℝ Conv.Space)
    (hξ : Measurable[F 0] ξ) (iξ : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b) (pb : Tail.Pred F (readField b)) :
    CompactPositive D d b ξ :=
  compact e hξ iξ hb pb (finite D d (threshold_pos _ _).le hb pb)

end Unified.Local20.Band

#check Unified.Local20.Band.positive
#check Unified.Local20.Band.compact_positive
#print axioms Unified.Local20.Band.positive_meas
#print axioms Unified.Local20.Band.positive
#print axioms Unified.Local20.Band.finite
#print axioms Unified.Local20.Band.compact_positive

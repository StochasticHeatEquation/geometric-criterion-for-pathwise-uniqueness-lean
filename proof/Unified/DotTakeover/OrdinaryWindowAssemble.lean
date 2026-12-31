import Unified.DotTakeover.OrdinaryWindowLimsup
import Unified.DotTakeover.OrdinaryWindowRate

noncomputable section
open MeasureTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowLR

/-- Analytic ordinary-window assembly. Its inputs are pointwise bridge/order
and compact-start closed-window estimates, not a uniform-in-start conclusion.
Exact original LR truncation, first-passing dyadic lengths, original exponent. -/
theorem ordinary_assembly {k σ τ K A E : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (hστ : σ < τ)
    (hβ : 2*τ+k/2 < 1) (hK : 0 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ∀ v : ℝ≥0, 0 < s → s ≤ (v:ℝ) → (v:ℝ) ≤ 1/2 →
      let H := (v:ℝ)+s
      let b := s/H
      let B := H^k/b
      let L := cutoffLog k b
      let β := 2*τ+k/2
      ∀ p q : ℕ → FM → ℝ → ℝ≥0∞,
      (∀ n μ x, p n μ x ≤ 1) →
      (∀ n μ x, x ∈ Icc (-2:ℝ) 2 → B < HeatStart.evolve μ H x → p n μ x ≤ ENNReal.ofReal (A*b^2)) →
      (∀ n μ x R, 1 ≤ R →
        HeatStart.evolve μ H (x-nearShift H R) ≤ 2*B →
        HeatStart.evolve μ H (x+nearShift H R) ≤ 2*B →
        p n μ x ≤ q n (cut μ H R L x) x+ENNReal.ofReal (E*b^2)) →
      (∀ R : ℝ, 1 ≤ R → ∀ m : ℝ≥0,
        limsup (fun n => ⨆ z ∈ relativeFamily (cutRadius H R L) m, q n z.2 z.1) atTop ≤
          ENNReal.ofReal (K*b^τ*(L*R)^β)) →
      limsup (fun n => ⨆ μ : FM, ordinaryAverage (p n μ)) atTop ≤ ENNReal.ofReal (M*b^σ) := by
  obtain ⟨M,hM,rate⟩ := weighted_rate hk hσ hστ hβ hK hA hE
  refine ⟨M,hM,?_⟩
  intro s v hs hsv hv H b B L β p q prob high order transfer
  have hH : 0 < H := by dsimp [H]; positivity
  have hH1 : H ≤ 1 := by dsimp [H]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1/2 := by dsimp [b]; apply (div_le_iff₀ hH).mpr; dsimp [H]; linarith
  have hL : 0 ≤ L := zero_le_one.trans (cutoff_one hk hb hb1)
  obtain ⟨N,_,_,hN⟩ := dyadic_last hb hb1
  let w := fun j : ℕ => K*b^τ*(L*(2:ℝ)^j)^β
  have hw j : 0 ≤ w j := by dsimp [w]; positivity
  have passing (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (hj : j ≤ N) :
      ∀ᶠ n in atTop, ∀ μ x, x ∈ first μ H B j → p n μ x ≤ ENNReal.ofReal (w j+δ+E*b^2) := by
    have hR : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    obtain ⟨m,hm,hcut⟩ := cut_relative (B:=B) hH hR hL
    have lim := transfer (2^j) hR m
    have hlt : ENNReal.ofReal (w j) < ENNReal.ofReal (w j+δ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [hw j] : 0 < w j+δ)).mpr (by linarith)
    have hv := (limsup_le_iff').mp lim _ hlt
    filter_upwards [hv] with n hn
    intro μ x hx
    have hmem := hcut μ x hx.1 hx.2.1
    have qle : q n (cut μ H (2^j) L x) x ≤ ENNReal.ofReal (w j+δ) := by
      let z : ℝ × FM := (x,cut μ H (2^j) L x)
      have hi : q n z.2 z.1 ≤ ⨆ (_ : z ∈ relativeFamily (cutRadius H (2^j) L) m), q n z.2 z.1 :=
        le_iSup (fun _ : z ∈ relativeFamily (cutRadius H (2^j) L) m => q n z.2 z.1) hmem
      exact (le_iSup_of_le z hi).trans hn
    have h := order n μ x (2^j) hR hx.2.2.1.1 hx.2.2.1.2
    exact (h.trans (add_le_add qle le_rfl)).trans_eq
      (ENNReal.ofReal_add (by linarith [hw j]) (by positivity)).symm
  have h := uniform_dyadic_limsup hH hH1 N p w hw (mul_nonneg hA (sq_nonneg _))
    (mul_nonneg hE (sq_nonneg _)) prob high passing
  exact h.trans (ENNReal.ofReal_le_ofReal (rate b hb hb1 N hN))

end Unified.DotTakeover.OrdinaryWindowLR
#print axioms Unified.DotTakeover.OrdinaryWindowLR.ordinary_assembly

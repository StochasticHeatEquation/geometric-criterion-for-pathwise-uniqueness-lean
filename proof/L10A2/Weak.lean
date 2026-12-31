import L10A2.Inverse

/-! Algebra of signed mild equations. The same input M is used at both damping levels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

def act (T : ℝ≥0) (u f : Pt → ℝ) := ∫ p, u p * f p ∂strip T

def weight (r : ℝ) (b u : Pt → ℝ) (p : Pt) := u p * (r - b p)

def rhs (M : Measure Pt) (T : ℝ≥0) (r : ℝ) (b u f : Pt → ℝ) :=
  (∫ q, f q ∂M) + act T (weight r b u) f

def Weak (D : Dom) (M : Measure Pt) (T : ℝ≥0) (r : ℝ) (b u : Pt → ℝ) : Prop :=
  ∀ f : Pt → ℝ, BTest f → act T u f = rhs M T r b u (back D r T f)

theorem weight_bt (r : ℝ) (hb : BTest b) : BTest (fun p => r - b p) := by
  obtain ⟨hm,C,hc⟩ := hb
  exact ⟨measurable_const.sub hm,‖r‖+C,fun p =>
    (norm_sub_le _ _).trans (add_le_add le_rfl (hc p))⟩

theorem weight_int (r : ℝ) (hb : BTest b) (hu : Integrable u (strip T)) :
    Integrable (weight r b u) (strip T) := bmul hu (weight_bt r hb)

theorem act_comb (hu : Integrable u (strip T)) (hf : BTest f) (hg : BTest g) (a : ℝ) :
    act T u (fun p => f p + a * g p) = act T u f + a * act T u g := by
  have eq (p : Pt) : u p * (f p + a * g p) = u p * f p + a * (u p * g p) := by ring
  unfold act
  simp_rw [eq]
  rw [integral_add (bmul hu hf) ((bmul hu hg).const_mul a),integral_const_mul]

theorem rhs_comb [IsFiniteMeasure M] (r : ℝ) (hb : BTest b)
    (hu : Integrable u (strip T)) (hf : BTest f) (hg : BTest g) (a : ℝ) :
    rhs M T r b u (fun p => f p + a * g p) = rhs M T r b u f + a * rhs M T r b u g := by
  unfold rhs
  rw [act_comb (weight_int r hb hu) hf hg,integral_add (bint hf) ((bint hg).const_mul a),
    integral_const_mul]
  ring

theorem rhs_shift (M : Measure Pt) (r : ℝ) (hb : BTest b)
    (hu : Integrable u (strip T)) (hf : BTest f) :
    rhs M T r b u f = rhs M T 0 b u f + r * act T u f := by
  have eq (p : Pt) : weight r b u p * f p =
      weight 0 b u p * f p + r * (u p * f p) := by unfold weight; ring
  unfold rhs act
  simp_rw [eq]
  rw [integral_add (bmul (weight_int 0 hb hu) hf) ((bmul hu hf).const_mul r),integral_const_mul]
  ring

theorem undamped_test (a : Single D r T) (hr : 0 ≤ r) (hf : BTest f) :
    back D 0 T (fun p => f p + (-r) * back D r T f p) = back D r T f := by
  rw [back_comb D le_rfl T hf (back_bt D hr T hf)]
  funext q
  rw [back_reverse a hr hf q]
  ring

theorem damped_test (a : Single D r T) (hr : 0 ≤ r) (hf : BTest f) :
    back D r T (fun p => f p + r * back D 0 T f p) = back D 0 T f := by
  rw [back_comb D hr T hf (back_bt D le_rfl T hf)]
  funext q
  exact (single_back a hr hf q).symm

theorem weak_iff [IsFiniteMeasure M] (a : Single D r T) (hr : 0 ≤ r)
    (hb : BTest b) (hu : Integrable u (strip T)) :
    Weak D M T 0 b u ↔ Weak D M T r b u := by
  constructor
  · intro h f hf
    have hg := back_bt D hr T hf
    have he := h _ (comb hf hg (-r))
    rw [undamped_test a hr hf,act_comb hu hf hg] at he
    rw [rhs_shift M r hb hu hg]
    linarith only [he]
  intro h f hf
  have hg := back_bt D le_rfl T hf
  have he := h _ (comb hf hg r)
  rw [damped_test a hr hf,act_comb hu hf hg,rhs_shift M r hb hu hg] at he
  linarith only [he]

/-- For one deterministic prefix, the strict-past part of the raw reading.
The mass issued exactly at S is kept outside the space-time integral. -/
def observed (D : Dom) (M : Measure Pt) (T S : ℝ≥0) (r : ℝ) (b u : Pt → ℝ)
    (φ : ℝ → ℝ) := rhs M T r b u (test D r S φ)

theorem observed_eq [IsFiniteMeasure M] (a : Single D r T) (hr : 0 ≤ r)
    (hb : BTest b) (hu : Integrable u (strip T)) (h : Weak D M T 0 b u)
    {S : ℝ≥0} (hS : S ≤ T) (hf : BTest φ) :
    observed D M T S 0 b u φ = observed D M T S r b u φ := by
  have hg := test_bt D hr S hf
  have he : test D 0 S φ =
      fun q => test D r S φ q + r * back D 0 T (test D r S φ) q :=
    funext (test_reverse a hr hS hf)
  unfold observed
  rw [he,rhs_comb 0 hb hu hg (back_bt D le_rfl T hg),← h _ hg,rhs_shift M r hb hu hg]

end Unified.Theory11.BandClosure.A2
end

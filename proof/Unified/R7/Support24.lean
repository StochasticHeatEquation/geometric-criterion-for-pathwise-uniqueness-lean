import Mathlib
import Unified.Theory06.Terminal
import Unified.Theory07.ActualY
import Unified.Theory07.PerturbRows
import SheTheorem.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- cert-support-proof. The bounds use the actual nineteen entries.
   The row decoders for other tests are separate obligations. -/
noncomputable section
open MeasureTheory Filter Real
open Unified.Theory07 Unified.Theory07.Grid
namespace SHEUnified.Group24.R7Support
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n z : ℝ → ℝ} {β : ℝ}

def vec (n : ℝ → ℝ) (β : ℝ) : Unified.Theory06.Row :=
  fun i => if h : i < 19 then actualY n β ⟨i,h⟩ else 0

theorem variance (hz : Moments n z) : (avg n z)^2 ≤ second n z := by
  let r := avg n z
  have h : 0 ≤ ∫ x, n x * z x ^ 2 - 2*r*(n x*z x) + r^2*n x := by
    apply integral_nonneg_of_ae
    filter_upwards [hz.prob.nonneg] with x hx
    change 0 ≤ n x * z x ^ 2 - 2*r*(n x*z x) + r^2*n x
    nlinarith only [mul_nonneg hx (sq_nonneg (z x-r))]
  have e := integral_add' (hz.square.sub (hz.first.const_mul (2*r)))
    (hz.prob.integrable.const_mul (r^2))
  rw [integral_sub' hz.square (hz.first.const_mul (2*r)), integral_const_mul,
    integral_const_mul, hz.prob.mass] at e
  simp only [Pi.add_apply,Pi.sub_apply] at e
  rw [e] at h
  change 0 ≤ second n z - 2*r*r + r^2*1 at h
  change r^2 ≤ second n z
  linarith

theorem tilt_cap {x : ℝ} (hn : 0 ≤ n x) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    (zeta phiZero β n x)^2 / gauss x ≤ zeta phiZero β n x + 3*n x := by
  have hg := (gauss_bounds x).1
  have hf := phiZero_pos
  let t := n x / phiZero / gauss x
  have ht : 0 ≤ t := by unfold t; positivity
  have he : zeta phiZero β n x = gauss x * t^β := by
    unfold zeta t
    rw [rpow_sub hg, rpow_one, div_rpow (div_nonneg hn hf.le) hg.le]
    ring
  have hc : gauss x * t ≤ 3*n x := by
    unfold t
    rw [mul_div_cancel₀ _ hg.ne', phiZero, one_div, div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨by norm_num, by linarith [Real.pi_le_four]⟩) hn
  have hd : (t^β)^2 ≤ t^β+t := by
    rcases le_total t 1 with h|h
    · have ht' := Real.rpow_nonneg ht β
      rw [pow_two]
      exact (mul_le_of_le_one_right ht' (rpow_le_one ht h hb)).trans
        (le_add_of_nonneg_right ht)
    · rw [← rpow_mul_natCast ht]
      have hle : β * (↑(2:ℕ) : ℝ) ≤ 1 := by norm_num; linarith
      exact (rpow_le_rpow_of_exponent_le h hle).trans
        (by rw [rpow_one]; exact le_add_of_nonneg_left (Real.rpow_nonneg ht _))
  rw [he, show (gauss x * t^β)^2 / gauss x = gauss x * (t^β)^2 by field_simp]
  exact (mul_le_mul_of_nonneg_left hd hg.le).trans (by rw [mul_add]; exact add_le_add le_rfl hc)

theorem large_bounds (hn : Density n) (hb : 0 ≤ β) (hp : β ≤ 1/2) :
    let z := zeta phiZero β n
    let Q := avg n (fun x => z x ^ 2 / gauss x)
    Integrable (fun x => n x * (z x^2 / gauss x)) ∧
      (avg n z)^2 ≤ second n z ∧ second n z ≤ Q ∧ Q ≤ avg n z + 3*diag n := by
  intro z Q
  have hz : Moments n z := zeta_moments phiZero_pos hn hb hp
  have hi := hz.first.add (hn.square.const_mul 3)
  have hu : ∀ᵐ x ∂volume, n x * (z x^2/gauss x) ≤ n x*z x+3*(n x*n x) := by
    filter_upwards [hn.nonneg] with x hx
    exact (mul_le_mul_of_nonneg_left (tilt_cap hx hb hp) hx).trans_eq (by unfold z; ring)
  have hq : Integrable (fun x => n x * (z x^2/gauss x)) := by
    refine hi.mono' (hn.integrable.aemeasurable.mul
      ((hz.meas.aemeasurable.pow_const (2:ℕ)).div gauss_meas.aemeasurable)).aestronglyMeasurable ?_
    filter_upwards [hn.nonneg,hu] with x hx hu'
    rw [Real.norm_of_nonneg (mul_nonneg hx (div_nonneg (sq_nonneg _) (gauss_bounds x).1.le))]
    exact hu'
  refine ⟨hq, variance hz, integral_mono_ae hz.square hq ?_, ?_⟩
  · filter_upwards [hn.nonneg] with x hx
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (gauss_bounds x).1).mpr
      (mul_le_of_le_one_right (sq_nonneg _) (gauss_bounds x).2)) hx
  · have h := integral_mono_ae hq hi hu
    rw [integral_add' hz.first (hn.square.const_mul 3), integral_const_mul] at h
    simpa only [Q, avg, diag, pow_two] using h

theorem avg_cap (hn : Density n) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    avg n f ≤ 1 := by
  refine le_trans ?_ hn.mass.le
  refine integral_mono_of_nonneg ?_ hn.integrable ?_
  · filter_upwards [hn.nonneg] with x hx
    exact mul_nonneg hx (hf x).1
  · filter_upwards [hn.nonneg] with x hx
    exact mul_le_of_le_one_right hx (hf x).2

theorem bounds (hn : Density n) (h₂ : Integrable (fun x => n x * x^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) : Unified.Theory06.Bounds (vec n β) := by
  let z := zeta phiZero β n
  let l : ℝ := 119/100
  have hl : 0 < l := by unfold l; norm_num
  have hz : Moments n z := zeta_moments phiZero_pos hn hb hp
  have hr := avg_nonneg hn hz.pos
  have hc : interaction l n n ≤ 1 := avg_cap hn (potential_bounds hl hn)
  have hg : avg n gauss ≤ 1 := avg_cap hn (fun x => ⟨(gauss_bounds x).1.le,(gauss_bounds x).2⟩)
  have ht : avg n (fun x => x^2*gauss x) ≤ 1 := by
    apply avg_cap hn
    intro x
    refine ⟨mul_nonneg (sq_nonneg _) (gauss_bounds x).1.le,?_⟩
    rw [gauss,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    nlinarith only [Real.quadratic_le_exp_of_nonneg (show 0 ≤ x^2/2 by positivity),
      sq_nonneg (x^2/2-1)]
  have hu : pairDistance n ≤ 1 := by
    have aux (x y : ℝ) : 0 ≤ l*|x-y| * kernel l x y ∧ l*|x-y| * kernel l x y ≤ 1 := by
      have h : 0 ≤ l*|x-y| := by positivity
      refine ⟨mul_nonneg h (exp_pos _).le,?_⟩
      rw [kernel,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith [Real.add_one_le_exp (l*|x-y|)]
    exact avg_cap hn fun x => ⟨avg_nonneg hn (Eventually.of_forall fun y => (aux x y).1),
      avg_cap hn (aux x)⟩
  have hZ : avg n (fun x => gauss x*(1-gauss x)) ≤ 1 := by
    apply avg_cap hn
    intro x
    obtain ⟨ha,ha'⟩ := gauss_bounds x
    exact ⟨mul_nonneg ha.le (sub_nonneg.mpr ha'),
      (mul_le_of_le_one_right ha.le (by linarith)).trans ha'⟩
  have hG2 := pow_le_pow_left₀
    (avg_nonneg hn (f := gauss) (Eventually.of_forall fun x => (gauss_bounds x).1.le)) hg 2
  have hC2 := pow_le_pow_left₀ (avg_nonneg hn (f := potential l n) (Eventually.of_forall fun x => (potential_bounds hl hn x).1)) hc 2
  rw [one_pow] at hG2 hC2
  have hm (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      (∫ x, n x*z x*f x) ≤ avg n z := by
    refine integral_mono_of_nonneg ?_ hz.first ?_
    · filter_upwards [hn.nonneg,hz.pos] with x hx hx'
      exact mul_nonneg (mul_nonneg hx hx') (hf x).1
    · filter_upwards [hn.nonneg,hz.pos] with x hx hx'
      exact mul_le_of_le_one_right (mul_nonneg hx hx') (hf x).2
  have hv : coupling l n z ≤ avg n z := hm _ (potential_bounds hl hn)
  have hh : avg n (fun x => z x*gauss x) ≤ avg n z := by
    simpa only [avg,mul_assoc] using hm gauss (fun x => ⟨(gauss_bounds x).1.le,(gauss_bounds x).2⟩)
  have hrc := mul_le_of_le_one_right hr hc
  have hrg := mul_le_of_le_one_right hr hg
  obtain ⟨_,hr2,hB,hQ⟩ := large_bounds hn hb hp
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [vec,dif_pos hi]
    exact actualY_nonneg hn h₂ hb hp _
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hc
    · exact hg
    · exact ht
    · exact hu
    · exact hZ
    · exact hG2
    · exact hC2
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact hrc
    · exact hv
    · exact hrg
    · exact hh
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact hr2.trans (hB.trans hQ)
    · exact hB.trans hQ
    · exact hQ

/-- Every row in the list may have its own test, interval vector and integer scale. -/
inductive RowRule (q p : ℝ) : SupportRow → Prop where
  | sharp (b : ℝ) (hb : 0 < b) : RowRule q p (energyRow b)
  | perturb (b y u a : ℝ) (hb : 0 < b) (hy : 0 < y) (hy' : y < 1)
      (hu : 0 < u) (ha : 0 < a) (hs : linSlope p y ≤ 1) :
      RowRule q p (perturbRow b q p y u a)

theorem rows {q p : ℝ} (hq : 0 ≤ q) (hp : p ≤ 1/2) (vs : List Dense)
    (tests : ∀ v ∈ vs, ∃ (t : ℤ) (c : Columns) (m : SupportRow), below t v c = true ∧ (∀ i, inside (c i) (m i)) ∧ RowRule q p m)
    (hn : Density n) (h₂ : Integrable (fun x => n x * x^2))
    (ha : q ≤ β) (hb : β ≤ p) :
    Unified.Theory06.Bounds (vec n β) ∧ ∀ v ∈ vs, rowValue v (actualY n β) ≤ 0 := by
  refine ⟨bounds hn h₂ (hq.trans ha) (hb.trans hp),?_⟩
  intro v hv
  obtain ⟨t,c,m,ht,hi,hr⟩ := tests v hv
  refine Unified.Theory07.Grid.transfer ht hi (actualY_nonneg hn h₂ (hq.trans ha) (hb.trans hp)) ?_
  cases hr with
  | sharp b h => exact energyRow_valid h hn rfl rfl rfl
  | perturb b y u a h h1 h2 h3 h4 h5 =>
    exact perturbRow_valid h hn hq ha hb hp h1 h2 h3 h4 h5 rfl rfl rfl rfl rfl rfl rfl rfl

theorem replay {A : Unified.Theory06.Tensor}
    (hn : Density n) (h₂ : Integrable (fun x => n x * x^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) (h : Unified.Theory06.Packed.Replay (vec n β) A) :
    Unified.Theory06.Amplitude (vec n β) A :=
  h.amplitude (bounds hn h₂ hb hp) rfl

end SHEUnified.Group24.R7Support
end

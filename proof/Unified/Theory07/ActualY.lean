import Unified.Theory07.GridEnergy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Unified.Theory07.Grid
open Real MeasureTheory
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def width (n : ℝ → ℝ) := avg n (fun x => x^2) - (avg n id)^2
def pairDistance (n : ℝ → ℝ) := avg n fun x =>
  avg n (fun y => (119/100)*|x-y| * kernel (119/100) x y)

/-- Zero-based order in cert-data, with a single density and exponent. -/
def actualY (n : ℝ → ℝ) (β : ℝ) : SupportRow :=
  let z := zeta phiZero β n
  let r := avg n z
  let C := interaction (119/100) n n
  let G := avg n gauss
  ![1,r,r^2,width n,(avg n id)^2,diag n,C,r*C,coupling (119/100) n z,G,r*G,
    avg n (fun x => x^2*gauss x), avg n (fun x => z x*gauss x),second n z,
    pairDistance n,avg n (fun x => (z x)^2/gauss x),avg n (fun x => gauss x*(1-gauss x)),G^2,C^2]

variable {n : ℝ → ℝ} {β : ℝ}

theorem avg_nonneg (hn : Density n) {f : ℝ → ℝ} (hf : ∀ᵐ x ∂volume, 0 ≤ f x) :
    0 ≤ avg n f := by
  apply integral_nonneg_of_ae
  filter_upwards [hn.nonneg,hf] with x hx hx'
  exact mul_nonneg hx hx'

theorem width_nonneg (hn : Density n) (h₂ : Integrable (fun x => n x * x^2)) :
    0 ≤ width n := by
  let m := avg n id
  by_cases hi : Integrable (fun x => n x * id x)
  · have hp : 0 ≤ ∫ x, n x*x^2 - 2*m*(n x*id x) + m^2*n x := by
      apply integral_nonneg_of_ae
      filter_upwards [hn.nonneg] with x hx
      simp only [id_eq,Pi.zero_apply]
      nlinarith only [mul_nonneg hx (sq_nonneg (x-m))]
    have he := integral_add' (h₂.sub (hi.const_mul (2*m))) (hn.integrable.const_mul (m^2))
    rw [integral_sub' h₂ (hi.const_mul (2*m)),integral_const_mul,integral_const_mul,hn.mass] at he
    simp only [Pi.add_apply,Pi.sub_apply] at he
    rw [he] at hp
    change 0 ≤ avg n (fun x => x^2) - 2*m*m + m^2*1 at hp
    change 0 ≤ avg n (fun x => x^2) - m^2
    linarith
  · have he : avg n id = 0 := integral_undef hi
    simp only [width,he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
    exact avg_nonneg hn (Filter.Eventually.of_forall fun x => sq_nonneg x)

theorem actualY_nonneg (hn : Density n) (h₂ : Integrable (fun x => n x * x^2))
    (hb : 0 ≤ β) (hp : β ≤ 1/2) (i : Fin 19) : 0 ≤ actualY n β i := by
  have hz := (zeta_moments phiZero_pos hn hb hp).pos
  have hr := avg_nonneg hn hz
  have hg := avg_nonneg hn (Filter.Eventually.of_forall fun x => (gauss_bounds x).1.le)
  have hc : 0 ≤ interaction (119/100) n n := signed_nonnegative (by norm_num) hn.integrable
  have hv : 0 ≤ coupling (119/100) n (zeta phiZero β n) := by
    apply integral_nonneg_of_ae
    filter_upwards [hn.nonneg,hz] with x hx hx'
    exact mul_nonneg (mul_nonneg hx hx') (potential_bounds (by norm_num) hn x).1
  have hd : 0 ≤ diag n := integral_nonneg fun x => sq_nonneg _
  have ht := avg_nonneg hn (f := fun x => x^2 * gauss x)
    (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gauss_bounds x).1.le)
  have hh := avg_nonneg hn (f := fun x => zeta phiZero β n x * gauss x)
    (hz.mono fun x hx => mul_nonneg hx (gauss_bounds x).1.le)
  have hs : 0 ≤ second n (zeta phiZero β n) :=
    avg_nonneg hn (Filter.Eventually.of_forall fun x => sq_nonneg (zeta phiZero β n x))
  have hu : 0 ≤ pairDistance n := by
    apply avg_nonneg hn
    refine Filter.Eventually.of_forall fun x => avg_nonneg hn (Filter.Eventually.of_forall fun y => ?_)
    unfold kernel
    positivity
  have hq := avg_nonneg hn (f := fun x => (zeta phiZero β n x)^2 / gauss x)
    (Filter.Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (gauss_bounds x).1.le)
  have hl := avg_nonneg hn (f := fun x => gauss x*(1-gauss x))
    (Filter.Eventually.of_forall fun x =>
      mul_nonneg (gauss_bounds x).1.le (sub_nonneg.mpr (gauss_bounds x).2))
  have hw := width_nonneg hn h₂
  fin_cases i <;> simp only [actualY,Matrix.cons_val_zero',Matrix.cons_val_succ'] <;>
    first | assumption | positivity

def rowValue (v : Dense) (Y : SupportRow) := ∑ i : Fin 19, (v[i]:ℝ)*Y i

theorem firstSharp_valid (hn : Density n) (h₂ : Integrable (fun x => n x * x^2))
    (hb : 322/1000 ≤ β) (hp : β ≤ 340/1000) :
    ∃ v, decodeRow firstSharp = some v ∧
      below (2^41) v (sharpGrid (bval 95)) = true ∧ rowValue v (actualY n β) ≤ 0 :=
  sharp_valid sharp220 hn (actualY_nonneg hn h₂ (by linarith) (by linarith) (β := β)) rfl rfl rfl

#print axioms width_nonneg
#print axioms actualY_nonneg
#print axioms firstSharp_valid
end Unified.Theory07.Grid

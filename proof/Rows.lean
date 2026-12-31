import Unified.Local19.Panels
import Mathlib
noncomputable section
namespace CertRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

-- Packed slots 0,1,3,4,5,6,7,8,9,10,11,12,14,19,20. Substitute z*c=d.
def P (z d a k p α : ℝ) (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => (z*a) * F 0 + (z*k*d) * F 5 + (z/2) * F 1 + (z/2) * F 2
  | 1 => (z*(17/25)*d) * F 9 + (z*(17/25)*d^2) * F 10 + (-(z*(17/25)*d)) * F 11 + (z*(17/25)*α*p) * F 12
  | 2 => (-(z^2/(2*d))) * F 1 + (-(z^2/(2*d))) * F 2
  | 3 => (-(z^2/(2*d))) * F 1 + (-(z^2/(2*d))) * F 2 + (-(z^2/2)) * F 6
  | 4 => (-(2*d*(119/100))) * F 3
  | 5 => (z*a+d*(119/100)^2) * F 3 + (z*k*d) * F 7
  | 6 => (z*(17/25)*α*p) * F 12 + (-(z*(17/25)*(α+p)*d)) * F 13 + (z*(17/25)*d^2) * F 14
  | 7 => (-(2*z*(17/25)*α*p)) * F 12 + (2*z*(17/25)*α*d) * F 13
  | 8 => (z*a-d/2) * F 4 + (z*k*d) * F 8
  | 9 => (-(z*(17/25)*p*d)) * F 15 + (z*(17/25)*d^2) * F 16
  | 10 => ((z+d)/2) * F 4
  | 11 => (z*(17/25)*α*d) * F 15
  | 12 => (z/2) * F 3
  | 13 => (-1) * F 0
  | 14 => (-1) * F 0 + (-1) * F 4
  | _ => 0

def err (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * e 0 + 1 * e 5 + 1 * e 1 + 1 * e 2
  | 1 => 1 * e 9 + 1 * e 10 + 1 * e 11 + 3 * e 12
  | 2 => 1 * e 1 + 1 * e 2
  | 3 => 1 * e 1 + 1 * e 2 + 1 * e 6
  | 4 => 3 * e 3
  | 5 => 4 * e 3 + 1 * e 7
  | 6 => 3 * e 12 + 3 * e 13 + 1 * e 14
  | 7 => 5 * e 12 + 4 * e 13
  | 8 => 3 * e 4 + 1 * e 8
  | 9 => 2 * e 15 + 1 * e 16
  | 10 => 1 * e 4
  | 11 => 2 * e 15
  | 12 => 1 * e 3
  | 13 => 1 * e 0
  | 14 => 1 * e 0 + 1 * e 4
  | _ => 0

theorem combine {a b c d e f : ℝ} (h : |a-b| ≤ e) (g : |c-d| ≤ f) :
    |a+c-(b+d)| ≤ e+f := by
  rw [show a+c-(b+d) = a-b+(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h g)

theorem scaled {a b e c K : ℝ} (hc : |c| ≤ K) (h : |a-b| ≤ e) :
    |c*a-c*b| ≤ K*e := by
  rw [← mul_sub,abs_mul]
  exact mul_le_mul hc h (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem variation {z d a k p α : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hd : 1/2 ≤ d) (hd' : d ≤ 1) (ha : |a| ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 6/5) (hu : 0 ≤ α) (hu' : α ≤ 11/5)
    {F G e : ℕ → ℝ} (h : ∀ i < 17, |F i-G i| ≤ e i) (j : ℕ) (hj : j < 15) :
    |P z d a k p α F j - P z d a k p α G j| ≤ err e j := by
  have hd0 : 0 < d := by linarith
  have hza : |z*a| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hz]
    exact (mul_le_mul hz' ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h0 : |z*a| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hza).1,(abs_le.mp hza).2]
  have h1 : |z*k*d| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*1*1 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h2 : |z/2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1/2 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h3 : |z*(17/25)*d| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*1 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h4 : |z*(17/25)*d^2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*1^2 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h5 : |-(z*(17/25)*d)| ≤ 1 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*1 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h6 : |z*(17/25)*α*p| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*(11/5)*(6/5) : ℝ) ≤ 3 by norm_num)
    gcongr <;> linarith
  have h7 : |-(z^2/(2*d))| ≤ 1 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1^2/(2*(1/2)) : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h8 : |-(z^2/2)| ≤ 1 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1^2/2 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h9 : |-(2*d*(119/100))| ≤ 3 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (2*1*(119/100) : ℝ) ≤ 3 by norm_num)
    gcongr <;> linarith
  have h10 : |z*a+d*(119/100)^2| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hza).1,(abs_le.mp hza).2]
  have h11 : |-(z*(17/25)*(α+p)*d)| ≤ 3 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*(11/5+6/5)*1 : ℝ) ≤ 3 by norm_num)
    gcongr <;> linarith
  have h12 : |-(2*z*(17/25)*α*p)| ≤ 5 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (2*1*(17/25)*(11/5)*(6/5) : ℝ) ≤ 5 by norm_num)
    gcongr <;> linarith
  have h13 : |2*z*(17/25)*α*d| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (2*1*(17/25)*(11/5)*1 : ℝ) ≤ 4 by norm_num)
    gcongr <;> linarith
  have h14 : |z*a-d/2| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hza).1,(abs_le.mp hza).2]
  have h15 : |-(z*(17/25)*p*d)| ≤ 2 := by
    rw [abs_neg]
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*(6/5)*1 : ℝ) ≤ 2 by norm_num)
    gcongr <;> linarith
  have h16 : |(z+d)/2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show ((1+1)/2 : ℝ) ≤ 1 by norm_num)
    gcongr <;> linarith
  have h17 : |z*(17/25)*α*d| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (show (1*(17/25)*(11/5)*1 : ℝ) ≤ 2 by norm_num)
    gcongr <;> linarith
  have h18 : |(-1:ℝ)| ≤ 1 := by
    norm_num
  interval_cases j
  · exact (combine (combine (combine (scaled h0 (h 0 (by decide))) (scaled h1 (h 5 (by decide)))) (scaled h2 (h 1 (by decide)))) (scaled h2 (h 2 (by decide))))
  · exact (combine (combine (combine (scaled h3 (h 9 (by decide))) (scaled h4 (h 10 (by decide)))) (scaled h5 (h 11 (by decide)))) (scaled h6 (h 12 (by decide))))
  · exact (combine (scaled h7 (h 1 (by decide))) (scaled h7 (h 2 (by decide))))
  · exact (combine (combine (scaled h7 (h 1 (by decide))) (scaled h7 (h 2 (by decide)))) (scaled h8 (h 6 (by decide))))
  · exact (scaled h9 (h 3 (by decide)))
  · exact (combine (scaled h10 (h 3 (by decide))) (scaled h1 (h 7 (by decide))))
  · exact (combine (combine (scaled h6 (h 12 (by decide))) (scaled h11 (h 13 (by decide)))) (scaled h4 (h 14 (by decide))))
  · exact (combine (scaled h12 (h 12 (by decide))) (scaled h13 (h 13 (by decide))))
  · exact (combine (scaled h14 (h 4 (by decide))) (scaled h1 (h 8 (by decide))))
  · exact (combine (scaled h15 (h 15 (by decide))) (scaled h4 (h 16 (by decide))))
  · exact (scaled h16 (h 4 (by decide)))
  · exact (scaled h17 (h 15 (by decide)))
  · exact (scaled h2 (h 3 (by decide)))
  · exact (scaled h18 (h 0 (by decide)))
  · exact (combine (scaled h18 (h 0 (by decide))) (scaled h18 (h 4 (by decide))))

def shape (x : ℝ) := if x ≤ 2/5 then (1:ℝ) else 10*((1/x-1)/2)-13/2

theorem panel_variation {x β : ℝ} (hl : 1/3 ≤ x) (hr : x ≤ 1633/4000)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) {F G e : ℕ → ℝ}
    (h : ∀ i < 17, |F i-G i| ≤ e i) (j : ℕ) (hj : j < 15) :
    let d := (2-β)*x
    let p := d+β
    let A := P (1-β) d (shape x) ((1/x-1)/2) p (1+p)
    |A F j-A G j| ≤ err e j := by
  intro d p A
  have hx : 0 < x := by linarith
  have h1 : 1/x ≤ 3 := (div_le_iff₀ hx).mpr (by linarith)
  have h2 : 21/10 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
  have hs : |shape x| ≤ 1 := by
    unfold shape
    split
    · norm_num
    · have ht : 1/x ≤ 5/2 := (div_le_iff₀ hx).mpr (by linarith)
      rw [abs_le]; constructor <;> linarith
  have hd : 1/2 ≤ d := by unfold d; nlinarith
  have hd' : d ≤ 1 := by unfold d; nlinarith
  have hp : p ≤ 6/5 := by
    unfold p d
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1-x by linarith)]
  have hp0 : 0 ≤ p := by unfold p; linarith
  exact variation (by linarith) (by linarith) hd hd' hs (by linarith) (by linarith)
    hp0 hp (by linarith) (by linarith) h j hj

#print axioms combine
#print axioms scaled
#print axioms variation
#print axioms panel_variation

open Unified.Local19
def coeff (F : ℝ → ℝ → ℝ → ℕ → ℝ) (j : ℕ) (v x β : ℝ) :=
  let d := (2-β)*x
  let p := d+β
  P (1-β) d (shape x) ((1/x-1)/2) p (1+p) (F v x β) j

theorem zero_panel {X Y : Panel} {M : ℝ} (hm : 0 ≤ M)
    (F : ℝ → ℝ → ℝ → ℕ → ℝ) (j : ℕ) (hj : j < 15)
    (hx' : X.interval ⊆ globalX.interval) (hb' : Y.interval ⊆ globalBeta.interval)
    (hd : ParameterDiscs X Y (coeff F j 0) (2^14*M))
    {x β v : ℝ} (hx : x ∈ X.interval) (hb : β ∈ Y.interval)
    {e : ℕ → ℝ} (he : ∀ i < 17, |F v x β i - F 0 x β i| ≤ e i) :
    |coeff F j v x β - fit2 X Y (fun k l => coeff F j 0 (X.point k) (Y.point l)) x β| ≤
      err e j + envelope X Y M tableTolerance := by
  have h1 : x ∈ Set.Icc (1/3:ℝ) (1633/4000) := hx' hx
  have h2 : β ∈ Set.Icc (0:ℝ) (1/2) := hb' hb
  have hv : |coeff F j v x β - coeff F j 0 x β| ≤ err e j :=
    panel_variation h1.1 h1.2 h2.1 h2.2 he j hj
  have h := zero_panel_envelope hm hd hx hb hv
  refine h.trans (add_le_add le_rfl (le_add_of_nonneg_right ?_))
  unfold Panel.cost ampTolerance tableTolerance
  positivity
#print axioms zero_panel
end CertRows

import Glue9
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)


-- The weight for the single common lower clock is the heat kernel at scale a/2.
def witnessHeat (a y : ℝ) := (a/2:ℝ)^(-(1/2:ℝ))*φ*exp (-y^2/a)
def height (h : ℝ) := h^(-(P.k+1/2))*φ

theorem compare_exp {a h x R : ℝ} (ha : 0 < a) (hh : a ≤ h)
    (hx : |x| ≤ R) (y : ℝ) :
    exp (-R^2/a)*exp (-y^2/a) ≤ exp (-(x-y)^2/(2*h)) := by
  have hh' := ha.trans_le hh
  rw [← Real.exp_add,Real.exp_le_exp,← add_div]
  apply (div_le_div_iff₀ ha (by positivity : 0 < 2*h)).mpr
  have hx' : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hxy : (x-y)^2 ≤ 2*(R^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  nlinarith [mul_le_mul_of_nonneg_left hxy ha.le,
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R^2+y^2)]

theorem heat_window {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R : ℝ) :
    ∃ L H : ℝ, 0 < L ∧ 0 < H ∧ ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R →
      ∀ y, L*witnessHeat a y ≤ P.weight h x y ∧ P.weight h x y ≤ H := by
  have hc : ContinuousOn P.height (Icc a b) := by
    unfold height
    exact ((continuousOn_id : ContinuousOn id (Icc a b)).rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')).mul
      continuousOn_const
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < P.height t := by
    have ht' := ha.trans_le ht.1
    unfold height φ
    positivity
  obtain ⟨l,hl,ml⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  obtain ⟨u,hu,mu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  let c := (a/2:ℝ)^(-(1/2:ℝ))*φ
  have cp : 0 < c := by unfold c φ; positivity
  have lp := hp l hl
  refine ⟨P.height l*exp (-R^2/a)/c,P.height u,by positivity,hp u hu,?_⟩
  intro h hh x hx y
  change P.height l * exp (-R^2/a) / c * (c * exp (-y^2/a)) ≤
    P.height h * exp (-(x-y)^2/(2*h)) ∧
    P.height h * exp (-(x-y)^2/(2*h)) ≤ P.height u
  constructor
  · rw [← mul_assoc,div_mul_cancel₀ _ cp.ne',mul_assoc]
    exact mul_le_mul (ml hh) (compare_exp ha hh.1 hx y) (by positivity) (hp h hh).le
  have hpos := ha.trans_le hh.1
  have e : exp (-(x-y)^2/(2*h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x-y)])
      (by positivity))
  exact (mul_le_of_le_one_right (hp h hh).le e).trans (mu hh)

theorem pre_clock {T s : ℝ} (hT : 0 ≤ T) (Z M A B : ℝ → ℝ) (m : ℕ)
    (hs : 0 ≤ s) (ht : s < commonClock T Z M A B m) :
    1/((m:ℝ)+1) ≤ Z s ∧ max (M s) (max (A s) (B s)) ≤ (m:ℝ)+1 := by
  have st := ht.trans_le (clock_bounds hT Z M A B m).2
  by_contra he
  apply ht.not_ge
  apply csInf_le
  · refine ⟨0,?_⟩
    intro u hu
    rcases hu with rfl|hu
    · exact hT
    exact hu.1.1
  refine Or.inr ⟨⟨hs,st.le⟩,?_⟩
  rcases lt_or_ge (Z s) (1/((m:ℝ)+1)) with h|h
  · exact .inl h
  exact .inr (lt_of_not_ge fun e => he ⟨h,e⟩)
#print axioms pre_clock
#print axioms heat_window
end Gen.Par

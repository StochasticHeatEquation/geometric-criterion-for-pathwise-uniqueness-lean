import I15Literal
import DS5GateActualMarked09
import DS5GateActualWhite09
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open SHEUnified.PairFive (labels)
open SHEUnified.PairFive.Repair
open RectangleScreen (Label t x grid time space valT coordinates)
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace DS5.Gate09
universe u w
variable {h Q H a β K A D : ℝ} {hq : 2 < Q} {hk : 0 < K}

def label (hh : 0 < h) (j : Label h) : labels h :=
  ⟨((t j:ℝ),x j),by
    obtain ⟨lo,hi,lx,hx⟩ := coordinates hh j
    refine ⟨⟨lo,hi⟩,⟨lx,hx⟩,j.val.1,j.val.2,?_,?_⟩
    · simp only [t,valT hh,Int.cast_natCast]
    simp only [x,space,Int.cast_natCast]⟩

theorem labels_bijective (hh : 0 < h) : Function.Bijective (label hh) := by
  have hp := Real.sqrt_pos.mpr hh
  constructor
  · intro i j eq
    have ht : (t i:ℝ) = t j := congrArg (fun p : labels h => p.val.1) eq
    have hx : x i = x j := congrArg (fun p : labels h => p.val.2) eq
    rw [t,t,valT hh,valT hh] at ht
    unfold x space at hx
    have mt := mul_left_cancel₀ (by positivity : (2:ℝ)*h ≠ 0) (add_left_cancel ht)
    have mx := mul_left_cancel₀ (by positivity : (2:ℝ)*Real.sqrt h ≠ 0) (add_left_cancel hx)
    apply Subtype.ext
    exact Prod.ext (by exact_mod_cast mt) (by exact_mod_cast mx)
  intro e
  obtain ⟨ht,hx,m,n,em,en⟩ := e.property
  have pm : (0:ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ hh
    nlinarith [ht.1]
  have pn : (0:ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [hx.1]
  let ij := (m.toNat,n.toNat)
  have ti : (time h ij:ℝ) = e.val.1 := by
    have pm' : 0 ≤ m := by exact_mod_cast pm
    rw [valT hh,em]
    have cv : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg pm'
    simp only [ij,cv]
  have xi : space h ij = e.val.2 := by
    have pn' : 0 ≤ n := by exact_mod_cast pn
    rw [space,en]
    have cv : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg pn'
    simp only [ij,cv]
  have inside : ij ∈ grid h :=
    (RectangleScreen.inside hh ij).mpr ⟨ti.trans_le ht.2,xi.trans_le hx.2⟩
  exact ⟨⟨ij,inside⟩,Subtype.ext (Prod.ext ti xi)⟩

def cellEquiv (hh : 0 < h) : Label h ≃ labels h :=
  Equiv.ofBijective (label hh) (labels_bijective hh)

/-- Feed the last conclusion of rectangle_weights_literal directly to every
    original R14 forward trial. The weight comparison may hold only a.s. -/
theorem screen_of_rectangle (z : Stage.{u,w} Q H a β K A D hq hk)
    (U : Paths.Process z.Ω) (weights : Label z.h → z.Ω → ℝ)
    (k L b C : ℝ) (N : ℕ)
    (rect : ∀ j ω, 0 < weights j ω →
      let V := U (t j-z.h.toNNReal) ω
      RectangleScreen.zoom z.h k (x j) V ∈ RectangleScreen.box L ∧ ∀ i ≤ N,
        (b^i)^(-k) * Localized.heat V (127*b^i+z.h) (x j) ≤ C)
    : letI := z.m
      letI := z.pr
      (∀ j, (z.d true (label z.hh j)).w =ᵐ[z.P] weights j) →
      ∀ e, Screen (z.d true e) U k L b C N := by
  letI := z.m
  letI := z.pr
  intro matchW e
  obtain ⟨j,rfl⟩ := (labels_bijective z.hh).2 e
  have ht : (z.d true (label z.hh j)).t = t j :=
    NNReal.eq (z.time true (label z.hh j))
  have hx : (z.d true (label z.hh j)).x = x j := z.centre true _
  filter_upwards [matchW j] with ω hw hp
  rw [ht,hx]
  exact rect j ω (hw ▸ hp)

#print axioms labels_bijective
#print axioms screen_of_rectangle
end DS5.Gate09

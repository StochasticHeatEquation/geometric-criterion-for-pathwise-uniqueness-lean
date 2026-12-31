import Unified.Theory15.WeakPastDetectionVisits
import Unified.Theory15.WeakPastDetectionGrowth

/-! The two translated outer grids cover both endpoints of [-2,2].
Take the strict radius step for the physical kernel from the growth and
off-box bounds. The inner centres used in the visit theorem are separate. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology ENat
noncomputable section
namespace Unified.Local17.Physical
open Unified.Theory15 Unified.Theory14.StrictVisits
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : Law} {α γ b M r C : ℝ}

def boundaryOuterCentre (b : ℝ) (n : ℕ)
    (j : Bool × Fin (Theory11.SpectralCover.number b n)) : ℝ :=
  Theory11.SpectralCover.center b n j.2 + if j.1 then (1:ℝ) else -1

def boundaryOuterWindow (b : ℝ) (n : ℕ)
    (j : Bool × Fin (Theory11.SpectralCover.number b n)) : Set ℝ :=
  Ioo (boundaryOuterCentre b n j - Real.sqrt (b^n))
    (boundaryOuterCentre b n j + Real.sqrt (b^n))

theorem boundary_outer_cover (hb : 0 < b) (n : ℕ) :
    Icc (-2:ℝ) 2 ⊆ ⋃ j, boundaryOuterWindow b n j := by
  rintro x ⟨h₁,h₂⟩
  rcases le_total x 0 with le|ge
  · have a : x+1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
    obtain ⟨i,l,u⟩ := mem_iUnion.mp (Theory11.SpectralCover.interval_cover hb n a)
    refine mem_iUnion.mpr ⟨(false,i),?_⟩
    simp only [boundaryOuterWindow,boundaryOuterCentre,Bool.false_eq_true,ite_false,mem_Ioo]
    unfold Theory11.SpectralCover.width at l u
    constructor <;> linarith
  · have a : x-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
    obtain ⟨i,l,u⟩ := mem_iUnion.mp (Theory11.SpectralCover.interval_cover hb n a)
    refine mem_iUnion.mpr ⟨(true,i),?_⟩
    simp only [boundaryOuterWindow,boundaryOuterCentre,ite_true,mem_Ioo]
    unfold Theory11.SpectralCover.width at l u
    constructor <;> linarith

theorem boundary_outer_size (hb : b ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (Fintype.card (Bool × Fin (Theory11.SpectralCover.number b n)) : ℝ) ≤
      8 * b ^ (-(n:ℝ)/2) := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    neg_div,Real.rpow_neg hb.1.le,show (n:ℝ)/2=(1/2:ℝ)*n by ring,
    Real.rpow_mul_natCast hb.1.le,← inv_pow]
  linarith [Theory11.SpectralCover.num hb n]

omit m in
theorem boundary_terminal_canonical (X : Paths.Process Ω) :
    terminalBoundary X = Theory14.canonicalBoundary X 1 := by
  funext w
  unfold terminalBoundary lateBoundary Theory14.canonicalBoundary
  rw [Real.toNNReal_one,← frontier_compl]
  congr 1
  ext x
  change ¬ 0 < (Shift.recoveredProfile (X 1 w) x : ℝ) ↔
    (Shift.recoveredProfile (X 1 w) x : ℝ) = 0
  rw [not_lt]
  exact ⟨fun t => le_antisymm t (NNReal.coe_nonneg _),fun t => t.le⟩

theorem boundary_origin_hit_formula
    (sol : BoundaryPower P F (Theory11.SpectralCover.translated 0) X u K α γ)
    (x s : ℝ) (hs : 0 < s) (le : s ≤ 1) :
    P.real (cellHit (terminalBoundary X) (Ioo (x-Real.sqrt s) (x+Real.sqrt s))) =
      readQ K focus (powerIndex α γ) s (CriticalGeometry.unitHit K)
        (Theory11.SpectralCover.translated x) := by
  let k := powerIndex α γ
  have e := Theory14.weak_boundary_hit_scaling sol (Theory11.SpectralCover.translated_ne 0)
    zero_lt_one x (Real.sqrt s) (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt le)
  have f : CriticalGeometry.focus 1 k x (Theory11.SpectralCover.translated 0) =
      Theory11.SpectralCover.translated x := translated_focus k x
  rw [Real.sq_sqrt hs.le,div_one] at e
  change _ = CriticalGeometry.unitQ K k s (CriticalGeometry.unitHit K)
    (CriticalGeometry.focus 1 k x (Theory11.SpectralCover.translated 0)) at e
  rw [f] at e
  rw [boundary_terminal_canonical]
  exact e

set_option maxHeartbeats 2600000 in
theorem boundary_strict_radius_of_growth (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hc : 0 ≤ C)
    (off : ∀ ν ∉ box Y Z M, act (transition K (powerIndex α γ) b) V ν ≤ b ^ (3/2:ℝ) * V ν)
    (growth : ∀ n : ℕ, ∀ ν, (act (transition K (powerIndex α γ) b))^[n] V ν ≤
      C * r^n * V ν) : Real.sqrt b < r := by
  obtain ⟨Ω,m,P,pr,F,rc,ic,X,u,sol⟩ := boundary_origin_witness actual
  let k := powerIndex α γ
  let Γ := terminalBoundary X
  let H := Cover11.hit Γ (Icc (-1) 1)
  obtain ⟨D,hd,est⟩ := geometry_hit_estimates actual
  obtain ⟨starts,unit,_⟩ := actual_states actual
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  have ini (ν : FM) : K 0 ν = Measure.dirac ν := (unit ν).1
  have law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ := fun s hs μ => (starts μ).heat s hs
  have sem (t s : ℝ≥0) : K s ∘ₖ K t = K (t+s) := by
    ext μ E he
    rw [Kernel.comp_apply,(unit μ).2.1 t s]
  have powers := wide_powers hb ini law (scale_law (actual_scaling actual) sem)
  have ph : 0 < P H := by
    have e := boundary_origin_hit_formula sol 0 1 zero_lt_one le_rfl
    simp only [Real.sqrt_one,zero_sub,zero_add,readQ,sub_self,Real.toNNReal_zero,ini,focus_one] at e
    rw [integral_dirac' _ _ (CriticalGeometry.unitHitMeas K).stronglyMeasurable] at e
    have p := (positive_state (A := CriticalGeometry.unitHit K) est.2.2
      ⟨_,Theory11.SpectralCover.translated_ne 0⟩).trans_eq e.symm
    exact (ENNReal.toReal_pos_iff.mp p).1.trans_le
      (measure_mono fun _ ⟨x,hx,h⟩ => ⟨x,hx,Ioo_subset_Icc_self h⟩)
  have hi := boundary_infinite_on_hit sol hb hm hr hc off growth
  have mx : Measurable (X 1) := (weak_dyadic_data sol one_pos).2.1.adapted.measurable
  have hit (n j) : MeasurableSet (cellHit Γ (boundaryOuterWindow b n j)) := by
    let x := boundaryOuterCentre b n j
    have p := Real.sqrt_pos.mpr (pow_pos hb.1 n)
    exact mx (boundary_window_borel (show x-Real.sqrt (b^n) < x+Real.sqrt (b^n) by linarith))
  refine strict_radius_of_cells (I := boundaryOuterWindow b) hb hr ph hi
    (boundaryOuterCentre b) (fun _ _ => rfl) (boundary_outer_cover hb.1) hit
    (boundary_outer_size hb) (mul_nonneg (mul_nonneg hd.le hc) Theory11.SpectralCover.weight_top_pos.le) ?_
  intro n j
  let x := boundaryOuterCentre b n j
  let ν := Theory11.SpectralCover.translated x
  have hs : b^n ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2.le⟩
  have a := (boundary_origin_hit_formula sol x (b^n) hs.1 hs.2).trans_le
    (read_unit_hit_bound (k := k) hs.1 (law _ hs) est.2.1 ν)
  have g : readQ K focus k (b^n) wide ν ≤ C * r^n * wide ν := by
    let v : State := ⟨ν,Theory11.SpectralCover.translated_ne x⟩
    change readQ K focus k (b^n) wide v.val ≤ C * r^n * wide v.val
    rw [← powers n,← restore_V,full_iterate hb.1 (law b ⟨hb.1,hb.2.le⟩ 0),
      restoreZero_val,restoreZero_val]
    exact growth n v
  refine a.trans ((mul_le_mul_of_nonneg_left (g.trans
    (mul_le_mul_of_nonneg_left (weighted_translated_origin x)
      (mul_nonneg hc (pow_nonneg ((Real.sqrt_nonneg b).trans hr.1) _)))) hd.le).trans_eq ?_)
  ring

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_outer_cover
#print axioms Unified.Local17.Physical.boundary_outer_cover
#check @Unified.Local17.Physical.boundary_outer_size
#print axioms Unified.Local17.Physical.boundary_outer_size
#check @Unified.Local17.Physical.boundary_terminal_canonical
#print axioms Unified.Local17.Physical.boundary_terminal_canonical
#check @Unified.Local17.Physical.boundary_origin_hit_formula
#print axioms Unified.Local17.Physical.boundary_origin_hit_formula
#check @Unified.Local17.Physical.boundary_strict_radius_of_growth
#print axioms Unified.Local17.Physical.boundary_strict_radius_of_growth

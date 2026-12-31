import Group12Main.GoodFrames
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open SHEUnified.Group11
open scoped BoundedContinuousFunction
variable {η δ t : ℝ}

lemma price_tv {u v : ℝ → ℝ≥0}
    (cu : Continuous u) (cv : Continuous v)
    (eu : μ.toMeasure = Paths.densityMeasure u)
    (ev : ν.toMeasure = Paths.densityMeasure v)
    (pe : 0 < η)
    (near : ∀ z ∈ Icc (-R) R, |(u z:ℝ)-(v z:ℝ)| ≤ 3*η) :
    localTV R μ ν ≤ 2 * (3*η * volume.real (Icc (-R) R)) := by
  let E := Icc (-R) R
  let D := densityError u v
  have le : (variation μ ν).toMeasure ≤ D + D := by
    rw [var_parts,eu,ev]
    refine add_le_add (Measure.sub_le_of_le_add (dominate _ _ cv.measurable)) ?_
    rw [show D = densityError v u from densityError_eq u v]
    exact Measure.sub_le_of_le_add (dominate _ _ cu.measurable)
  have b := densityError_bound near
  let q := ENNReal.ofReal (3*η) * volume E
  have ne : q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne
  have h : (variation μ ν).toMeasure E ≤ q + q := (le E).trans (add_le_add b b)
  unfold localTV Measure.real
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne,ne⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add ne ne,← two_mul]
  unfold q
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] <;> rfl

/-- First truncate the physical observation window. Then choose its
    density tolerance. No condition is imposed on the law outside it. -/
theorem cap_window (pb : 0 < b) (k t : ℝ) (pd : 0 < d) :
    ∃ R η : ℝ, 0 < η ∧ ∀ μ ν,
      sliceBudget b k μ ≤ t^2 → sliceBudget b k ν ≤ t^2 →
      localTV R μ ν ≤ 2 * (3*η * volume.real (Icc (-R) R)) →
      clipped (focus b k 0 μ) (focus b k 0 ν) ≤ d := by
  obtain ⟨z,pz,bz⟩ := shrink (t^2+t^2) (half_pos pd)
  obtain ⟨r,_,pg⟩ := local_tail pz
  let R := Real.sqrt b * r
  obtain ⟨η,pe,he⟩ := price_interval (heatKernel 128 0) (b^(-k-1/2)) R (half_pos pd)
  refine ⟨R,η,pe,?_⟩
  intro μ ν u v tv
  have a := (charge_bounds pb k μ).2.2.2.trans u
  have c := (charge_bounds pb k ν).2.2.2.trans v
  have h := (focus_local pb k r μ ν).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left tv (by positivity : 0 ≤ b^(-k-1/2))) (by norm_num : (0:ℝ) ≤ 2))
  have j := (mul_le_mul_of_nonneg_left h (heatKernel_nonneg 128 0)).trans he
  rw [mul_comm] at bz
  have w := (mul_le_mul_of_nonneg_left (add_le_add a c) pz.le).trans bz
  exact (min_le_right _ _).trans ((pg _ _).trans ((add_le_add j w).trans_eq (add_halves _)))

/-- No topological assumption on total variation is needed. The
    comparison is applied only on the two high probability sets. -/
theorem probe_window (pb : 0 < b) (k t : ℝ) (pd : 0 < d) :
    ∃ R η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (I : Type) (_ : Fintype I) (g : I → Resolve.Probe) (r : ℝ),
      0 < r ∧ (∀ i, Discount.Bound (g i)) ∧
      ∀ μ ∈ calmSet (sliceBudget b k) t R δ η, ∀ ν ∈ calmSet (sliceBudget b k) t R δ η,
        dist (cubePoint g μ) (cubePoint g ν) < r →
        clipped (focus b k 0 μ) (focus b k 0 ν) ≤ d := by
  obtain ⟨R,η,pe,h⟩ := cap_window pb k t pd
  refine ⟨R,η,pe,?_⟩
  intro δ pδ
  obtain ⟨I,fi,f,r,pr,ok,check⟩ := finite_bumps pδ pe R (t^2)
  let g := fun i => (⟨f i,(ok i).1,(ok i).2.1⟩ : Resolve.Probe)
  refine ⟨I,fi,g,r,pr,fun i => (ok i).2.2,?_⟩
  rintro μ ⟨hm,u,cu,eu⟩ ν ⟨hn,v,cv,ev⟩ close
  apply h μ ν hm hn
  apply price_tv cu.1 cv.1 eu ev pe
  apply check μ.toMeasure ν.toMeasure u v cu cv eu ev
    ((charge_bounds pb k μ).2.1.trans hm) ((charge_bounds pb k ν).2.1.trans hn)
  intro i
  have e := (dist_le_pi_dist (cubePoint g μ) (cubePoint g ν) i).trans_lt close
  rw [Subtype.dist_eq,Real.dist_eq] at e
  exact e

def terminal (b k : ℝ) (f : State → ℝ) (μ : FM) :=
  restoreZero 0 f (focus b k 0 μ)

theorem terminal_cost (pb : 0 < b) (k : ℝ) {f : State → ℝ}
    (h : CombinedBound V (modulus Y cost (1/8)) f A) (μ : FM) :
    |terminal b k f μ| ≤ (A+1) * Real.sqrt (sliceBudget b k μ) := by
  obtain ⟨N,S,pn,ps,le,dom,_⟩ := h
  have c := charge_bounds pb k μ
  have w := wide_sqrt _ c.1 c.2.2.1
  rw [← Real.sqrt_eq_rpow] at w
  exact (restore_size dom _).trans ((mul_le_mul_of_nonneg_left w pn).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))

theorem terminal_close (pb : 0 < b) (k : ℝ) {f : State → ℝ}
    (h : CombinedBound V (modulus Y cost (1/8)) f A)
    (hm : sliceBudget b k μ ≤ t^2) (hn : sliceBudget b k ν ≤ t^2)
    (near : clipped (focus b k 0 μ) (focus b k 0 ν) ≤ d) :
    |terminal b k f μ-terminal b k f ν| ≤
      2*A * ((1+t^2+t^2)^(1/2:ℝ) * d^(1/8:ℝ)) := by
  have a := (charge_bounds pb k μ).2.2.1.trans hm
  have c := (charge_bounds pb k ν).2.2.1.trans hn
  have le := add_le_add (add_le_add (le_refl (1:ℝ)) a) c
  have pa : 0 ≤ A := by
    obtain ⟨N,S,p,q,r,_⟩ := h
    exact (add_nonneg p q).trans r
  refine (clip_bound h _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans (load_one _ _)) le (by norm_num))
    (Real.rpow_le_rpow (clipped_nn _ _) near (by norm_num))
    (Real.rpow_nonneg (clipped_nn _ _) _) (by positivity)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.price_tv
#print axioms SHEUnified.Group12.Slice.price_tv
#check SHEUnified.Group12.Slice.cap_window
#print axioms SHEUnified.Group12.Slice.cap_window
#check SHEUnified.Group12.Slice.probe_window
#print axioms SHEUnified.Group12.Slice.probe_window
#check SHEUnified.Group12.Slice.terminal_cost
#print axioms SHEUnified.Group12.Slice.terminal_cost
#check SHEUnified.Group12.Slice.terminal_close
#print axioms SHEUnified.Group12.Slice.terminal_close

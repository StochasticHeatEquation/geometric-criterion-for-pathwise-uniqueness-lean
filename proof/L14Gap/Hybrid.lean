import L14Gap.Relative

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
variable {K : Law} {k b α γ : ℝ}


open Unified
variable {i : Option Stable.Index}

def hybrid (K : Law) (k b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ν : FM,
  ν.toMeasure ≤ μ.toMeasure → μ ≠ ν →
    quarterStep K k b η C μ ν ∨ weakStep K k b η μ ν

def tiny (K : Law) (k b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ μ ν : FM,
  ν.toMeasure ≤ μ.toMeasure → μ ≠ ν → localized k b η μ ν → gap μ ν < t →
    weakStep K k b η μ ν

theorem hybrid_of_tiny (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (h : tiny (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b) :
    hybrid (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) b := by
  intro η he
  let k := powerIndex (orderedAlpha i) γ
  obtain ⟨t,ht,hard⟩ := h η he
  obtain ⟨C,hc,step⟩ := outside_localized hg hb η he
  let M := (t ^ (1/4:ℝ))⁻¹
  refine ⟨max C M,hc.trans (le_max_left ..),?_⟩
  intro μ ν le ne
  by_cases hl : localized k b η μ ν
  · by_cases sm : gap μ ν < t
    · exact Or.inr (hard μ ν le ne hl sm)
    apply Or.inl
    refine enlarge ?_ (le_max_right C M)
    obtain ⟨_,p,⟨pr,x,y,ord⟩,_⟩ := ordered_pair_output hg
      (Theory09.ordered_power_weak_family hg) le ne hb.1 k
    refine ⟨p,pr,x,y,ord,∅,MeasurableSet.empty,?_,?_⟩
    · rw [setIntegral_empty]
      exact mul_nonneg (by positivity) (gap_pos ne).le
    rw [compl_empty,probReal_univ]
    unfold M
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    exact Real.rpow_le_rpow ht.le (le_of_not_gt sm) (by norm_num)
  exact Or.inl (enlarge (step μ ν le ne hl) (le_max_left ..))

theorem smoothing_of_hybrid {K : Law} {k b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
    (heat : ∀ μ, heatRead K b μ) (gate : hybrid K k b) :
    Smoothing (transition K k b) V (modulus Y cost (1/8)) := by
  intro ε he
  let B := priceH b k
  have hp : 0 < B := by
    have := hb.1
    unfold B priceH
    positivity
  let D := b^(-k)*Real.sqrt 128
  have pd : 0 < D := by unfold D; have := hb.1; positivity
  let E := B+2+(B+1+D)
  have pe : 0 < E := by unfold E; positivity
  let η := min 1 (ε/(4*E))
  have ep : 0 < η := by unfold η; positivity
  have η1 : η ≤ 1 := min_le_left ..
  have bound : η*E ≤ ε/4 := by
    have w := (le_div_iff₀ (by positivity : 0 < 4*E)).mp (min_le_right 1 (ε/(4*E)))
    change η * (4*E) ≤ ε at w
    linarith
  obtain ⟨C,hc,coup⟩ := gate η ep
  refine ⟨8*(B+1+C),by positivity,?_⟩
  intro f N S mf hn hs dom osc x y
  let L := ε/4*S + 2*(B+1+C)*N
  let g := act (full K k b) (restoreZero 0 f)
  have h (μ ν : FM) (hμν : (ν:Measure ℝ) ≤ (μ:Measure ℝ)) (ne : μ ≠ ν) :
      |g μ - g ν| ≤ L * charge μ ν :=
    by
      have pos : 0 ≤ charge μ ν := by
        unfold charge
        exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (load_one ..)) _)
          (Real.rpow_nonneg (gap_pos ne).le _)
      rcases coup μ ν hμν ne with a|a
      · refine (quarter_smooth hb heat ep hμν ne a mf hn hs dom osc).trans
          (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right ?_ hs) le_rfl) pos)
        exact le_trans (mul_le_mul_of_nonneg_left (show B+2 ≤ E by unfold E; linarith) ep.le) bound
      refine (relative_smooth hb heat ep hμν ne a mf hn hs dom osc).trans
        (mul_le_mul_of_nonneg_right ?_ pos)
      have p3 : η^3 ≤ η := pow_le_of_le_one ep.le η1 (by decide)
      have t := mul_le_mul_of_nonneg_left p3 (show 0 ≤ S*(B+1+D) by positivity)
      have r := mul_le_mul_of_nonneg_right bound hs
      unfold E at r
      change η*(B+2)*S + S*(B+1+D)*η^3 ≤ ε/4*S+2*(B+1+C)*N
      linarith only [t,r,show 0 ≤ 2*(B+1+C)*N by positivity]
  have u := unordered (show 0 ≤ L by unfold L; positivity) h (state x) (state y)
  have eq (i : Option State) : g (state i) = extZero (act (transition K k b) f) i := by
    unfold g
    rw [full_restored hb.1 (heat 0) mf k]
    cases i <;> simp only [state,extZero,restoreZero_zero,restoreZero_val]
  have e : 4*L = ε*S+8*(B+1+C)*N := by
    unfold L
    ring
  have hY (i : Option State) : Unified.Local17.Physical.moment (state i) 128 = extZero Y i := by
    cases i <;> simp only [state,extZero,Y,Unified.Local17.Physical.moment_zero]
  rw [eq,eq,e,charge,loadPair,hY,hY] at u
  exact u


end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.smoothing_of_hybrid
#print axioms SHEUnified.L14Gap.hybrid_of_tiny

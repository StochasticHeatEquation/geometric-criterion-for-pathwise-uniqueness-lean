import L14Gap.Quarter

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.L14Gap

def quarterStep (K : Law) (k b η C : ℝ) (μ ν : FM) :=
  ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
    p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
    (∀ᵐ w ∂p, (w.2 : Measure ℝ) ≤ (w.1 : Measure ℝ)) ∧
    ∃ G : Set (FM × FM), MeasurableSet G ∧
      (∫ w in G, gap w.1 w.2 ∂p) ≤ η^8 * gap μ ν ∧ p.real Gᶜ ≤ C * gap μ ν ^ (1/4:ℝ)

def quarterGate (K : Law) (k b : ℝ) := ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
  ∀ μ ν : FM, (ν : Measure ℝ) ≤ (μ : Measure ℝ) → μ ≠ ν → quarterStep K k b η C μ ν

variable {K : Law} {b k η C S N : ℝ} {μ ν : FM} {f : State → ℝ}

theorem quarter_smooth (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (he : 0 < η) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (ne : μ ≠ ν)
    (step : quarterStep K k b η C μ ν) (mf : Measurable f)
    (hn : 0 ≤ N) (hs : 0 ≤ S) (dom : ∀ x, |f x| ≤ N * V x)
    (osc : Osc (modulus Y cost (1/8)) f S) :
    let g := act (full K k b) (restoreZero 0 f)
    |g μ - g ν| ≤ (η*(priceH b k+2)*S + 2*(priceH b k+1+C)*N) * charge μ ν := by
  obtain ⟨p,prob,u,v,ord,G,mg,small,bad⟩ := step
  have i (x : FM) : Integrable (restoreZero 0 f) (full K k b x) :=
    ((wide_integrable hb.1 x (heat x) k).const_mul N).mono'
      (restore_meas mf).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact restore_size dom y)
  have ma := restore_meas mf
  let A := fun w : FM × FM => |restoreZero 0 f w.1 - restoreZero 0 f w.2|
  have ix := i μ
  have iy := i ν
  rw [← u,integrable_map_measure ma.aestronglyMeasurable measurable_fst.aemeasurable] at ix
  rw [← v,integrable_map_measure ma.aestronglyMeasurable measurable_snd.aemeasurable] at iy
  have av : |act (full K k b) (restoreZero 0 f) μ - act (full K k b) (restoreZero 0 f) ν| ≤
      ∫ w, A w ∂p := by
    rw [act,act,← u,← v,integral_map measurable_fst.aemeasurable ma.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable ma.aestronglyMeasurable]
    change |(∫ w, (restoreZero 0 f ∘ Prod.fst) w ∂p) -
      ∫ w, (restoreZero 0 f ∘ Prod.snd) w ∂p| ≤ _
    rw [← integral_sub ix iy]
    exact abs_integral_le_integral_abs
  obtain ⟨ih,eh⟩ := height_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v
  obtain ⟨id',_,_⟩ := distance_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v pair ord
  have crude (x y : FM) :
      |restoreZero 0 f x - restoreZero 0 f y| ≤ 2*N * loadPair x y ^ (1/2:ℝ) := by
    have a := wide_sqrt x (load_one x y) (by unfold loadPair; linarith [tail_nonneg y 128])
    have c := wide_sqrt y (load_one x y) (by unfold loadPair; linarith [tail_nonneg x 128])
    refine (abs_sub _ _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add ((restore_size dom x).trans (mul_le_mul_of_nonneg_left a hn))
      ((restore_size dom y).trans (mul_le_mul_of_nonneg_left c hn))
  refine av.trans (split_quarter (X := fun w : FM × FM => loadPair w.1 w.2)
    (Y := fun w => gap w.1 w.2) (B := priceH b k) (A := A)
    (zero_lt_one.trans_le (load_one μ ν)) (gap_pos ne) he hs hn ih id' (ix.sub iy).abs
    (fun w => zero_le_one.trans (load_one _ _)) (fun _ => tail_nonneg _ _)
    eh mg small bad ?_ (fun w => crude w.1 w.2))
  intro w
  exact (restore_osc osc w.1 w.2).trans_eq (mul_assoc _ _ _)


theorem smoothing_of_quarter {K : Law} {k b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
    (heat : ∀ μ, heatRead K b μ) (gate : quarterGate K k b) :
    Smoothing (transition K k b) V (modulus Y cost (1/8)) := by
  intro ε he
  let B := priceH b k
  have hp : 0 < B := by
    have := hb.1
    unfold B priceH
    positivity
  let η := ε/(4*(B+2))
  have ep : 0 < η := by unfold η; positivity
  obtain ⟨C,hc,coup⟩ := gate η ep
  refine ⟨8*(B+1+C),by positivity,?_⟩
  intro f N S mf hn hs dom osc x y
  let L := η*(B+2)*S + 2*(B+1+C)*N
  let g := act (full K k b) (restoreZero 0 f)
  have h (μ ν : FM) (hμν : (ν:Measure ℝ) ≤ (μ:Measure ℝ)) (ne : μ ≠ ν) :
      |g μ - g ν| ≤ L * charge μ ν :=
    quarter_smooth hb heat ep hμν ne (coup μ ν hμν ne) mf hn hs dom osc
  have u := unordered (show 0 ≤ L by unfold L; positivity) h (state x) (state y)
  have eq (i : Option State) : g (state i) = extZero (act (transition K k b) f) i := by
    unfold g
    rw [full_restored hb.1 (heat 0) mf k]
    cases i <;> simp only [state,extZero,restoreZero_zero,restoreZero_val]
  have e : 4*L = ε*S+8*(B+1+C)*N := by
    have a : η*(4*(B+2)) = ε := div_mul_cancel₀ _ (by positivity)
    unfold L
    rw [← a]
    ring
  have hY (i : Option State) : Unified.Local17.Physical.moment (state i) 128 = extZero Y i := by
    cases i <;> simp only [state,extZero,Y,Unified.Local17.Physical.moment_zero]
  rw [eq,eq,e,charge,loadPair,hY,hY] at u
  exact u


end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.quarter_smooth
#print axioms SHEUnified.L14Gap.smoothing_of_quarter

import L14Gap.Rare

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
variable {K : Law} {k b α γ : ℝ}


variable {η C S N : ℝ} {μ ν : FM} {f : State → ℝ}

def weakStep (K : Law) (k b η : ℝ) (μ ν : FM) :=
  ∃ p : Measure (FM × FM), IsProbabilityMeasure p ∧
    p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
    (∀ᵐ w ∂p, (w.2 : Measure ℝ) ≤ (w.1 : Measure ℝ)) ∧
    ∃ G : Set (FM × FM), MeasurableSet G ∧
      (∫ w in G, gap w.1 w.2 ∂p) ≤ η^8 * gap μ ν ∧ p.real Gᶜ ≤ η^8

theorem split_relative {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {X Y A : Ω → ℝ} {H d S B C η : ℝ} {G : Set Ω}
    (hh : 0 < H) (hd : 0 < d) (he : 0 < η) (hs : 0 ≤ S) (hy : (∫ ω, Y ω ∂p) ≤ C*d)
    (ix : Integrable X p) (iy : Integrable Y p) (ia : Integrable A p)
    (nx : ∀ ω, 0 ≤ X ω) (ny : ∀ ω, 0 ≤ Y ω)
    (ex : (∫ ω, X ω ∂p) ≤ B * H)
    (mg : MeasurableSet G) (ey : (∫ ω in G, Y ω ∂p) ≤ η^8 * d)
    (bad : p.real Gᶜ ≤ η^8)
    (fine : ∀ ω, A ω ≤ S * (X ω ^ (1/2:ℝ) * Y ω ^ (1/8:ℝ)))
    :
    (∫ ω, A ω ∂p) ≤
      (η*(B+2)*S + S*(B+1+C)*η^3) * (H ^ (1/2:ℝ) * d ^ (1/8:ℝ)) := by
  have a : (∫ ω in G, A ω ∂p) ≤
      S * (B+1+1) * (H ^ (1/2:ℝ) * (η^8*d) ^ (1/8:ℝ)) := by
    rw [← integral_indicator mg]
    refine mean_eighth hh (mul_pos (pow_pos he 8) hd) hs ix (iy.indicator mg)
      (ia.indicator mg) (ae_of_all _ nx) (ae_of_all _ fun ω => ?_) ex ?_ (ae_of_all _ fun ω => ?_)
    · exact indicator_nonneg (fun x _ => ny x) _
    · rw [integral_indicator mg,one_mul]
      exact ey
    · by_cases h : ω ∈ G
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact fine ω
      rw [indicator_of_notMem h,indicator_of_notMem h,Real.zero_rpow (by norm_num :
        (1/8:ℝ) ≠ 0),mul_zero,mul_zero]
  have b := rare_eighth hh hd hs he ix iy ia nx ny ex hy bad fine
  have e : (η^8*d) ^ (1/8:ℝ) = η * d ^ (1/8:ℝ) := by
    rw [Real.mul_rpow (by positivity) hd.le,← Real.rpow_natCast_mul he.le]
    norm_num
  rw [e] at a
  rw [← integral_add_compl mg ia]
  exact (add_le_add a b).trans_eq (by ring)

theorem relative_smooth (hb : b ∈ Ioc (0:ℝ) 1) (heat : ∀ μ, heatRead K b μ)
    (he : 0 < η) (pair : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) (ne : μ ≠ ν)
    (step : weakStep K k b η μ ν) (mf : Measurable f)
    (hn : 0 ≤ N) (hs : 0 ≤ S) (dom : ∀ x, |f x| ≤ N * V x)
    (osc : Osc (modulus Y cost (1/8)) f S) :
    let g := act (full K k b) (restoreZero 0 f)
    |g μ - g ν| ≤ (η*(priceH b k+2)*S + S*(priceH b k+1+b^(-k)*Real.sqrt 128)*η^3) * charge μ ν := by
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
  obtain ⟨id',_,ey⟩ := distance_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v pair ord
  refine av.trans (split_relative (X := fun w : FM × FM => loadPair w.1 w.2)
    (Y := fun w => gap w.1 w.2) (B := priceH b k) (A := A)
    (zero_lt_one.trans_le (load_one μ ν)) (gap_pos ne) he hs ey ih id' (ix.sub iy).abs
    (fun w => zero_le_one.trans (load_one _ _)) (fun _ => tail_nonneg _ _)
    eh mg small bad ?_)
  intro w
  exact (restore_osc osc w.1 w.2).trans_eq (mul_assoc _ _ _)

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.relative_smooth

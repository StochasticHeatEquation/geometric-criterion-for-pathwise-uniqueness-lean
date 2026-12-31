import Group12Main.Tents
import Group12Main.Pay
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace SHEUnified.Group12.Slice

variable {X E I : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
   [MeasurableSpace E] {Q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (Q n)]
   {A B t d ε : ℝ} {w : E → ℝ}

def GoodLaw (Q : Measure E) (w : E → ℝ) (G : Set E) (t d : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → E) (bad : Set Ω),
    IsProbabilityMeasure P ∧ Measurable Y ∧ P.map Y = Q ∧ P bad ≤ ENNReal.ofReal d ∧
      ∀ᵐ ω ∂P, ω ∉ bad → w (Y ω) ≤ t^2 → Y ω ∈ G

theorem via_finite {z : E → X} (mz : Measurable z)
    (conv : ∀ f : X → ℝ, Continuous f → Tendsto (fun n => ∫ x, f (z x) ∂Q (n+1))
      atTop (𝓝 (∫ x, f (z x) ∂Q 0)))
    (ha : 0 < A) (pt : 0 < t) (he : 0 < ε) (pd : 0 < d)
    (low : 2*A/t*B ≤ ε) (high : 2*A*t*d ≤ ε)
    (mw : Measurable w) (iw : ∀ n, Integrable w (Q n))
    (cost : ∀ n, (∫ u, w u ∂Q n) ≤ B) (nn : ∀ x, 0 ≤ w x)
    {F : E → I → ℝ} (mF : ∀ i, Measurable (fun x => F x i))
    (iF : ∀ n i, Integrable (fun x => F x i) (Q n))
    (u : ∀ x i, |F x i| ≤ A*Real.sqrt (w x))
    {G : Set E} (laws : ∀ n, GoodLaw (Q n) w G t d) (cap : ∀ x ∈ G, w x ≤ t^2)
    {δ : ℝ} (hd : 0 < δ)
    (close : ∀ x ∈ G, ∀ y ∈ G, dist (z x) (z y) < δ → ∀ i, |F x i - F y i| ≤ ε) :
    ∀ᶠ n in atTop, ∀ i, |(∫ x, F x i ∂Q (n+1)) - ∫ x, F x i ∂Q 0| ≤ 7*ε := by
  have size (x) (hx : x ∈ G) (i) : |F x i| ≤ A*t :=
    (u x i).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨pt.le,cap x hx⟩) ha.le)
  obtain ⟨s,p,a,c,b,sup,near⟩ := finite_interpolate z G F (mul_pos ha pt).le he hd size close
  let H (i : I) (x : E) := ∑ j ∈ s, a j i * p j (z x)
  have err (n i) : |(∫ x, F x i ∂Q n) - ∫ x, H i x ∂Q n| ≤ 3*ε := by
    have mh : Measurable (H i) := Finset.measurable_fun_sum _
      (fun j _ => measurable_const.mul ((c j).measurable.comp mz))
    have ih : Integrable (H i) (Q n) :=
      Integrable.of_bound mh.aestronglyMeasurable (A*t) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact sup _ _)
    obtain ⟨Ω,m,P,Y,S,pr,my,law,small,h⟩ := laws n
    refine pay ha pt he pd low high my law mw (iw n) (cost n) nn (mF i) (iF n i) mh ih
      (fun x => u x i) (fun x => sup _ _) small ?_
    filter_upwards [h] with ω hω
    exact fun g l => near (Y ω) (hω g l) i
  filter_upwards [tent_means (Q := fun n => Q (n+1)) (P := Q 0) mz s p c a he b conv] with n hn
  intro i
  have h : |(∫ x, H i x ∂Q (n+1)) - ∫ x, H i x ∂Q 0| ≤ ε := hn i
  have e := err 0 i
  rw [abs_sub_comm] at e
  refine (abs_sub_le _ (∫ x, H i x ∂Q (n+1)) _).trans
    ((add_le_add (err (n+1) i) ((abs_sub_le _ (∫ x, H i x ∂Q 0) _).trans
      (add_le_add h e))).trans_eq (by ring))

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.GoodLaw
#print axioms SHEUnified.Group12.Slice.GoodLaw
#check SHEUnified.Group12.Slice.via_finite
#print axioms SHEUnified.Group12.Slice.via_finite

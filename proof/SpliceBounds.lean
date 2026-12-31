import HeatMean

/- Exploratory covariance argument. The small-distance regime uses the
spectral Hölder modulus. In the other regime an adjustable Young bound
uses only a first heat moment and the mean cost of the splice. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def spliceRate (c θ : ℝ) := min (c/32) (c*θ/8)

theorem spliceDecay {c θ R : ℝ} (hc : 0 < c) (ht : 0 < θ) (hr : 0 ≤ R) :
    let h := Real.exp (-(spliceRate c θ * R))
    let d := Real.exp (-(c/2*R))
    0 < spliceRate c θ ∧ d^(2*θ) ≤ h^8 ∧ Real.exp (-(c*R)) ≤ (h^8)^2*d := by
  dsimp only
  have a : 0 < spliceRate c θ := by unfold spliceRate; positivity
  refine ⟨a,?_,?_⟩
  · rw [← Real.exp_mul,← Real.exp_natCast_mul,Real.exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (show spliceRate c θ ≤ c*θ/8 from min_le_right _ _) hr]
  · rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (show spliceRate c θ ≤ c/32 from min_le_left _ _) hr]

noncomputable def spliceCost (ν₀ ν₁ : FiniteMeasure ℝ) :=
  heatMoment (variationState ν₀ ν₁) 128

noncomputable def spectralHolder (Φ : FiniteMeasure ℝ → ℝ) (C θ : ℝ) : Prop :=
  ∀ ν ξ, |Φ ν - Φ ξ| ≤ C * (1+heatMoment ν 128+heatMoment ξ 128)^(1/2:ℝ) * spliceCost ν ξ ^ θ

theorem observableFourth {Φ : FiniteMeasure ℝ → ℝ} (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ν : FiniteMeasure ℝ) : Φ ν ^ 4 ≤ heatMoment ν 128 := by
  have h : 1 ≤ 1+heatMoment ν 1 := le_add_of_nonneg_right (heatMomentNonneg _ _)
  have q : Φ ν ≤ heatMoment ν 128 ^ (1/4:ℝ) :=
    (dom ν).2.trans (mul_le_of_le_one_right (Real.rpow_nonneg (heatMomentNonneg _ _) _)
      (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)))
  refine (pow_le_pow_left₀ (dom ν).1 q 4).trans_eq ?_
  rw [← Real.rpow_mul_natCast (heatMomentNonneg _ _)]
  norm_num

theorem spliceEnvelope {Φ : FiniteMeasure ℝ → ℝ} {C θ u d : ℝ}
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (reg : spectralHolder Φ C θ)
    (ht : 0 < θ) (hu : 0 < u) (hd : 0 < d) (cut : d^(2*θ) ≤ u)
    (ν ξ : FiniteMeasure ℝ) :
    (Φ ν - Φ ξ)^2 ≤ (C^2+1)*u*(1+heatMoment ν 128+heatMoment ξ 128) +
      (u*d)⁻¹ * spliceCost ν ξ := by
  have y := heatMomentNonneg ν 128
  have z := heatMomentNonneg ξ 128
  have p : 0 ≤ spliceCost ν ξ := heatMomentNonneg _ _
  by_cases h : spliceCost ν ξ ≤ d
  · have b := pow_le_pow_left₀ (abs_nonneg _) (reg ν ξ) 2
    have t : 0 < 1+heatMoment ν 128+heatMoment ξ 128 := by positivity
    rw [sq_abs,mul_pow,mul_pow,← Real.rpow_mul_natCast t.le,← Real.rpow_mul_natCast p,
      show θ*((2:ℕ):ℝ) = 2*θ by ring,show (1/2:ℝ)*((2:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at b
    refine b.trans ((mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow p h (by positivity : 0 ≤ 2*θ)).trans cut) (by positivity)).trans ?_)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_right_comm]
    gcongr
    linarith
  · have q : 1 ≤ u * ((u*d)⁻¹ * spliceCost ν ξ) := by
      rw [← mul_assoc,show u * (u*d)⁻¹ = d⁻¹ by field_simp]
      exact (one_le_inv_mul₀ hd).mpr (not_le.mp h).le
    have small (ν₀ : FiniteMeasure ℝ) :
        2*u * Φ ν₀ ^ 2 ≤ u^2 * heatMoment ν₀ 128 + 1 := by
      nlinarith [mul_le_mul_of_nonneg_left (observableFourth dom ν₀) (sq_nonneg u),
        sq_nonneg (u*Φ ν₀^2-1)]
    have pr := mul_nonneg (dom ν).1 (dom ξ).1
    apply le_of_mul_le_mul_left _ hu
    have q' : u * (Φ ν - Φ ξ)^2 ≤
        u * (u*(1+heatMoment ν 128+heatMoment ξ 128) + (u*d)⁻¹ * spliceCost ν ξ) := by
      nlinarith [small ν,small ξ,mul_nonneg hu.le pr,sq_nonneg u,
        mul_nonneg (sq_nonneg u) y,mul_nonneg (sq_nonneg u) z]
    refine q'.trans ?_
    gcongr
    nlinarith [mul_nonneg (sq_nonneg C) hu.le]

noncomputable def strongWeight (ν : FiniteMeasure ℝ) :=
  heatMoment ν 256 ^ (1/2:ℝ) * (1+heatMoment ν 1)^(-16:ℝ)

theorem strongLe (ν : FiniteMeasure ℝ) : strongWeight ν ≤ decorWeight ν := by
  let w := heatMoment ν 256
  let z := 1+heatMoment ν 1
  have hw : 0 ≤ w := heatMomentNonneg _ _
  have hz : 1 ≤ z := le_add_of_nonneg_right (heatMomentNonneg _ _)
  change w^(1/2:ℝ)*z^(-16:ℝ) ≤ w^(1/4:ℝ)*z^(-8:ℝ) + w^(3/4:ℝ)*z^(-8:ℝ)
  rw [← add_mul]
  have p : 0 < z := by linarith
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hz (by norm_num)) (by positivity) (by positivity)
  rcases le_total w 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge' hw h (by norm_num) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num)).trans (le_add_of_nonneg_left (by positivity))


theorem spliceInterpolation (ν : FiniteMeasure ℝ) :
    (1+heatMoment ν 256) * strongWeight ν ^ 3 ≤ 2 * decorWeight ν ^ 4 := by
  let w := heatMoment ν 256
  let z := 1+heatMoment ν 1
  have hw : 0 ≤ w := heatMomentNonneg _ _
  have hz : 1 ≤ z := le_add_of_nonneg_right (heatMomentNonneg _ _)
  have pz := zero_lt_one.trans_le hz
  change (1+w)*(w^(1/2:ℝ)*z^(-16:ℝ))^3 ≤ 2*(w^(1/4:ℝ)*z^(-8:ℝ)+w^(3/4:ℝ)*z^(-8:ℝ))^4
  have cmp (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 3) :
      w^p ≤ (w^(1/4:ℝ)+w^(3/4:ℝ))^4 := by
    have eq : w^p = (w^(p/4))^4 := by
      rw [← Real.rpow_mul_natCast hw,show p/4*((4:ℕ):ℝ) = p by norm_num]
    rw [eq]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rcases le_total w 1 with h|h
    · exact (Real.rpow_le_rpow_of_exponent_ge' hw h (by norm_num) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_add_of_nonneg_left (by positivity))
  rw [← add_mul,mul_pow,mul_pow,← mul_assoc,← mul_assoc,
    ← Real.rpow_mul_natCast hw,← Real.rpow_mul_natCast pz.le,← Real.rpow_mul_natCast pz.le,
    show (1/2:ℝ)*((3:ℕ):ℝ) = 3/2 by norm_num]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hz (by norm_num)) (by positivity) (by positivity)
  rw [add_mul,one_mul,mul_comm w,← Real.rpow_add_one' hw (by norm_num),two_mul]
  exact add_le_add (cmp _ (by norm_num) (by norm_num)) (cmp _ (by norm_num) (by norm_num))

theorem spliceL2 {L C h : ℝ} (ν : FiniteMeasure ℝ) (p : 0 ≤ L) (pc : 0 ≤ C) (ph : 0 < h)
    (rough : L ≤ C*h^8*(1+heatMoment ν 256)) (sharp : L ≤ C*strongWeight ν) :
    L ≤ 2*C*h^2*decorWeight ν := by
  have u := decorWeightNonneg ν
  apply le_of_not_gt
  intro g
  have strict := pow_lt_pow_left₀ g (by positivity) (by decide : (4:ℕ) ≠ 0)
  have b := mul_le_mul rough (pow_le_pow_left₀ p sharp 3) (by positivity) (p.trans rough)
  have d := mul_le_mul_of_nonneg_left (spliceInterpolation ν) (by positivity : 0 ≤ C^4*h^8)
  have e := mul_nonneg (by positivity : 0 ≤ C^4*h^8) (by positivity : 0 ≤ decorWeight ν ^ 4)
  nlinarith only [strict,b,d,e]


noncomputable def spliceC (C M : ℝ) := (C^2+6)*M

variable {S : Type*} [MeasurableSpace S] {Q : Measure S} {A A' B B' : S → FiniteMeasure ℝ}
    {C M c θ R h : ℝ} {ν ξ : FiniteMeasure ℝ} {Φ : FiniteMeasure ℝ → ℝ}

/-- Marginal heat and spectral estimates and the original mean total
variation coupling cost. No joint spectral-product estimate occurs. -/
noncomputable def spliceSide (Q : Measure S) (Φ : FiniteMeasure ℝ → ℝ) (ν : FiniteMeasure ℝ)
    (A A' : S → FiniteMeasure ℝ) (M c R : ℝ) : Prop :=
  MemLp (fun w => Φ (A w)) 2 Q ∧ MemLp (fun w => Φ (A' w)) 2 Q ∧
  (∫ w, Φ (A w)^2 ∂Q) ≤ M*strongWeight ν ∧
  (∫ w, Φ (A' w)^2 ∂Q) ≤ M*strongWeight ν ∧
  Integrable (fun w => 1+heatMoment (A w) 128+heatMoment (A' w) 128) Q ∧
  (∫ w, 1+heatMoment (A w) 128+heatMoment (A' w) 128 ∂Q) ≤ M*(1+heatMoment ν 256) ∧
  Integrable (fun w => spliceCost (A w) (A' w)) Q ∧
  (∫ w, spliceCost (A w) (A' w) ∂Q) ≤ M*Real.exp (-(c*R))*heatMoment ν 256

theorem spliceCovers (C : ℝ) (hm : 0 ≤ M) : M ≤ spliceC C M :=
  le_mul_of_one_le_left hm (by nlinarith [sq_nonneg C])

theorem spliceSquared (hm : 0 ≤ M) (hc : 0 < c) (ht : 0 < θ) (hr : 0 ≤ R)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (reg : spectralHolder Φ C θ)
    (side : spliceSide Q Φ ν A A' M c R) :
    (∫ w, (Φ (A w)-Φ (A' w))^2 ∂Q) ≤
      2*spliceC C M*Real.exp (-(spliceRate c θ * R))^2*decorWeight ν := by
  obtain ⟨p,p',b,b',i,u,j,v⟩ := side
  let h := Real.exp (-(spliceRate c θ * R))
  let d := Real.exp (-(c/2*R))
  have ph : 0 < h := Real.exp_pos _
  have pd : 0 < d := Real.exp_pos _
  obtain ⟨_,cut,dec⟩ := spliceDecay hc ht hr
  have t := p.sub p'
  have ii := (memLp_two_iff_integrable_sq t.aestronglyMeasurable).mp t
  have w := heatMomentNonneg ν 256
  have pc := hm.trans (spliceCovers C hm)
  refine spliceL2 ν (integral_nonneg fun _ => sq_nonneg _) pc ph ?_ ?_
  · have q := integral_mono ii ((i.const_mul ((C^2+1)*h^8)).add (j.const_mul ((h^8*d)⁻¹)))
      (fun x => spliceEnvelope dom reg ht (pow_pos ph 8) pd cut (A x) (A' x))
    rw [integral_add' (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul] at q
    have a := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (C^2+1)*h^8)
    have k : (h^8*d)⁻¹ * (∫ x, spliceCost (A x) (A' x) ∂Q) ≤ M*h^8*heatMoment ν 256 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      refine v.trans ?_
      have e : Real.exp (-(c*R)) ≤ (h^8)^2*d := dec
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hm) w).trans_eq (by ring)
    refine (q.trans (add_le_add a k)).trans ?_
    unfold spliceC
    nlinarith only [mul_nonneg (mul_nonneg hm (pow_nonneg ph.le 8)) w,
      mul_nonneg hm (pow_nonneg ph.le 8)]
  · have l := (memLp_two_iff_integrable_sq p.aestronglyMeasurable).mp p
    have r := (memLp_two_iff_integrable_sq p'.aestronglyMeasurable).mp p'
    have q := integral_mono ii (l.add r) (fun x => by
      simp only [Pi.sub_apply,Pi.add_apply]
      nlinarith [mul_nonneg (dom (A x)).1 (dom (A' x)).1])
    rw [integral_add' l r] at q
    have n : 0 ≤ strongWeight ν := by unfold strongWeight; have := heatMomentNonneg ν 1; positivity
    refine (q.trans (add_le_add b b')).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold spliceC; nlinarith [mul_nonneg (sq_nonneg C) hm]) n


theorem spliceProductBound {f f' g g' : S → ℝ} {K U V : ℝ} (hh : 0 < h)
    (a : MemLp f 2 Q) (a' : MemLp f' 2 Q) (b : MemLp g 2 Q) (b' : MemLp g' 2 Q)
    (fa : (∫ w, (f w-f' w)^2 ∂Q) ≤ 2*K*h^2*U)
    (gb : (∫ w, (g w-g' w)^2 ∂Q) ≤ 2*K*h^2*V)
    (sa : (∫ w, f' w^2 ∂Q) ≤ K*U) (sb : (∫ w, g w^2 ∂Q) ≤ K*V) :
    (∫ w, f w*g w ∂Q) - (∫ w, f' w*g' w ∂Q) ≤ 3*K*h*(U+V) := by
  have i := a.integrable_mul b
  have j := a'.integrable_mul b'
  have m := a.sub a'
  have n := b.sub b'
  have x := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
  have y := (memLp_two_iff_integrable_sq n.aestronglyMeasurable).mp n
  have z := (memLp_two_iff_integrable_sq a'.aestronglyMeasurable).mp a'
  have t := (memLp_two_iff_integrable_sq b.aestronglyMeasurable).mp b
  have cmp := integral_mono ((i.sub j).const_mul h)
    ((x.add y).add ((z.add t).const_mul (h^2))) (fun w => by
      simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
      nlinarith only [sq_nonneg (f w-f' w-h*g w),sq_nonneg (g w-g' w-h*f' w),
        sq_nonneg (f w-f' w),sq_nonneg (g w-g' w),sq_nonneg (h*g w),sq_nonneg (h*f' w)])
  rw [integral_const_mul,integral_sub' i j,integral_add' (x.add y) ((z.add t).const_mul (h^2)),
    integral_add' x y,integral_const_mul,integral_add' z t] at cmp
  apply le_of_mul_le_mul_left _ hh
  exact (cmp.trans (add_le_add (add_le_add fa gb)
    (mul_le_mul_of_nonneg_left (add_le_add sa sb) (sq_nonneg h)))).trans_eq (by ring)

theorem spliceCovariance (hm : 0 ≤ M) (hc : 0 < c) (ht : 0 < θ) (hr : 0 ≤ R)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (reg : spectralHolder Φ C θ)
    (left : spliceSide Q Φ ν A A' M c R) (right : spliceSide Q Φ ξ B B' M c R) :
    (∫ w, Φ (A w) * Φ (B w) ∂Q) - (∫ w, Φ (A' w) * Φ (B' w) ∂Q) ≤
      3*spliceC C M * Real.exp (-(spliceRate c θ*R)) * (decorWeight ν+decorWeight ξ) := by
  have bridge (π : FiniteMeasure ℝ) : M*strongWeight π ≤ spliceC C M*decorWeight π :=
    (mul_le_mul_of_nonneg_left (strongLe π) hm).trans
      (mul_le_mul_of_nonneg_right (spliceCovers C hm) (decorWeightNonneg _))
  exact spliceProductBound (Real.exp_pos _) left.1 left.2.1 right.1 right.2.1
    (spliceSquared hm hc ht hr dom reg left) (spliceSquared hm hc ht hr dom reg right)
    (left.2.2.2.1.trans (bridge ν)) (right.2.2.1.trans (bridge ξ))


theorem independentProduct [IsProbabilityMeasure Q]
    (mΦ : Measurable Φ) (ma : Measurable A) (mb : Measurable B)
    (ma' : Measurable A') (mb' : Measurable B')
    (prod : Q.map (fun w => (A' w,B' w)) = (Q.map A).prod (Q.map B)) :
    (∫ w, Φ (A' w)*Φ (B' w) ∂Q) = (∫ w, Φ (A w) ∂Q)*(∫ w, Φ (B w) ∂Q) := by
  have m : Measurable (fun p : FiniteMeasure ℝ × FiniteMeasure ℝ => Φ p.1*Φ p.2) :=
    (mΦ.comp measurable_fst).mul (mΦ.comp measurable_snd)
  rw [← integral_map (ma'.prodMk mb').aemeasurable m.aestronglyMeasurable,
    prod,integral_prod_mul,integral_map ma.aemeasurable mΦ.aestronglyMeasurable,
    integral_map mb.aemeasurable mΦ.aestronglyMeasurable]

end CriticalGeometry

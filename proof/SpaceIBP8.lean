import Stopped8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {a b : ℝ}

-- The boundary terms vanish on both ends, including the derivative of the spatial test.
theorem move_one {f g df dg : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (dg t) t)
    (hi : IntervalIntegrable df volume a b) (hj : IntervalIntegrable dg volume a b)
    (ha : f a = 0) (hb : f b = 0) :
    (∫ t in a..b, f t*dg t) = -(∫ t in a..b, df t*g t) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hi hj,ha,hb]
  ring

theorem move_scale {φ dφ Ψ dΨ : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt φ (dφ t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt Ψ (dΨ t) t)
    (hi : IntervalIntegrable dφ volume a b) (hj : IntervalIntegrable dΨ volume a b)
    (ha : φ a = 0) (hb : φ b = 0) :
    (∫ t in a..b, -(t*φ t*dΨ t)) = ∫ t in a..b, (φ t+t*dφ t)*Ψ t := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t => t*φ t) (φ t+t*dφ t) t := by
    intro t ht
    simpa only [one_mul,Pi.mul_def] using (hasDerivAt_id' t).mul (hf t ht)
  have hc : ContinuousOn φ (uIcc a b) := HasDerivAt.continuousOn hf
  have hI : IntervalIntegrable (fun t => φ t+t*dφ t) volume a b :=
    hc.intervalIntegrable.add (hi.continuousOn_mul continuousOn_id)
  rw [intervalIntegral.integral_neg,move_one hd hg hI hj (by simp [ha]) (by simp [hb]),neg_neg]

theorem move_space {φ dφ ddφ H dH ddH : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasDerivAt φ (dφ t) t)
    (hf' : ∀ t ∈ uIcc a b, HasDerivAt dφ (ddφ t) t)
    (hg : ∀ t ∈ uIcc a b, HasDerivAt H (dH t) t)
    (hg' : ∀ t ∈ uIcc a b, HasDerivAt dH (ddH t) t)
    (hi : IntervalIntegrable ddφ volume a b) (hj : IntervalIntegrable ddH volume a b)
    (ha : φ a = 0) (hb : φ b = 0) (ha' : dφ a = 0) (hb' : dφ b = 0) :
    (∫ t in a..b, φ t*ddH t) = ∫ t in a..b, ddφ t*H t := by
  have hi' : IntervalIntegrable dφ volume a b := (HasDerivAt.continuousOn hf').intervalIntegrable
  have hj' : IntervalIntegrable dH volume a b := (HasDerivAt.continuousOn hg').intervalIntegrable
  rw [move_one hf hg' hi' hj ha hb,move_one hf' hg hi hj' ha' hb',neg_neg]

-- The same event multiplies both sides, independently of the integration coordinate.
theorem common_event {u v : ℝ → ℝ} (p : Prop) [Decidable p]
    (e : (∫ t in a..b, u t) = ∫ t in a..b, v t) :
    (∫ t in a..b, if p then u t else 0) = ∫ t in a..b, if p then v t else 0 := by
  by_cases h : p
  · simpa only [h,ite_true] using e
  simp [h]
#print axioms move_space
#print axioms move_scale
end Gen.Par
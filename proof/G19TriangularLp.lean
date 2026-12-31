import Unified.DotTakeover.Survival.G19BTriple
import Actual.PathSpace
import Unified.DotTakeover.G23Fields
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Set Filter Unified
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle
namespace Slab

/-- No regularity or positivity away from zero is imposed on either input. -/
structure Range where
  α : ℝ
  j : ℝ
  ha : 1 < α
  hα : α ≤ 2
  hj : 1 ≤ j
  hj' : j ≤ 2

def params {α γ : ℝ} (ha : 1 < α) (hα : α ≤ 2) (hg : 1/α ≤ γ) (hk : γ < 1) :
    Range := ⟨α,α*γ,ha,hα,(div_le_iff₀' (zero_lt_one.trans ha)).mp hg,by nlinarith⟩

def slicesM (n : ℕ) := Clock.spaceTime n
def slabsOf (x : Space) : G23.Fields.E slicesM :=
  ⟨x.val,value (read x),NNReal.continuous_coe.measurable.comp (valid x).borel,
    fun n => ⟨SHEClosed.Actual.PathSpace.first x n,SHEClosed.Actual.PathSpace.next x n⟩⟩

theorem slabs_cont : Continuous slabsOf := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => coord_cont n

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {γ : ℝ}

theorem lift_cont (c : G23.Coeff γ) (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ)
    (n : ℕ) : Continuous (fun x : Lp ℝ q (Clock.spaceTime n) =>
      c.lift hg eq (measurable_snd : Measurable (Prod.snd : Plane → ℝ)) x) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x:=𝓝 x))).rpow_const_nhds_zero hg
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun y => c.lift_dist hg eq measurable_snd y x)

/-- Squaring is continuous from real L² to L¹ by the Hölder bilinear map. -/
def square (n : ℕ) (x : Lp ℝ 2 (Clock.spaceTime n)) : Lp ℝ 1 (Clock.spaceTime n) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (Clock.spaceTime n) 2 2 1 x x

theorem square_cont (n : ℕ) : Continuous (square n) :=
  (((ContinuousLinearMap.mul ℝ ℝ).holderL (Clock.spaceTime n) 2 2 1).continuous).clm_apply
    continuous_id

theorem square_ae (n : ℕ) (x : Lp ℝ 2 (Clock.spaceTime n)) :
    ⇑(square n x) =ᵐ[Clock.spaceTime n] fun z => x z * x z :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=1) x x

namespace Range

variable (r : Range)

def out := ENNReal.ofReal r.α
def mid := ENNReal.ofReal r.j

instance out_one : Fact (1 ≤ r.out) := ⟨ENNReal.one_le_ofReal.mpr r.ha.le⟩
instance mid_one : Fact (1 ≤ r.mid) := ⟨ENNReal.one_le_ofReal.mpr r.hj⟩

theorem half_pos : 0 < r.j/2 := by linarith [r.hj]
theorem half_le : r.j/2 ≤ 1 := by linarith [r.hj']
theorem inv_pos' : 0 < r.α⁻¹ := inv_pos.mpr (zero_lt_one.trans r.ha)
theorem inv_le : r.α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r.ha.le
theorem lo : 1 ≤ r.mid.toReal := by
  rw [mid,ENNReal.toReal_ofReal (zero_le_one.trans r.hj)]
  exact r.hj
theorem hi : r.mid.toReal ≤ 2 := by
  rw [mid,ENNReal.toReal_ofReal (zero_le_one.trans r.hj)]
  exact r.hj'
theorem finite : r.mid ≠ ∞ := ENNReal.ofReal_ne_top
theorem halfEq : r.mid = 2 * ENNReal.ofReal (r.j/2) := by
  have h : ENNReal.ofReal (2*(r.j/2)) = ENNReal.ofReal 2 * ENNReal.ofReal (r.j/2) :=
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)
  rw [show 2*(r.j/2) = r.j by ring] at h
  simpa [mid] using h
theorem rootEq : (1:ℝ≥0∞) = r.out * ENNReal.ofReal r.α⁻¹ := by
  rw [out,← ENNReal.ofReal_mul (zero_lt_one.trans r.ha).le,
    mul_inv_cancel₀ (zero_lt_one.trans r.ha).ne',ENNReal.ofReal_one]

def component (n : ℕ) (x : Space) : Lp ℝ r.mid (Clock.spaceTime n) :=
  G23.Fields.restrictJ r.lo r.hi r.finite n (slabsOf x)

theorem component_ae (n : ℕ) (x : Space) :
    ⇑(r.component n x) =ᵐ[Clock.spaceTime n] value (read x) :=
  (G23.Fields.restrictJ_ae r.lo r.hi r.finite n (slabsOf x)).trans
    (SHEClosed.Actual.PathSpace.first x n)

theorem component_cont (n : ℕ) : Continuous (r.component n) :=
  (G23.Fields.continuous_restrictJ r.lo r.hi r.finite n).comp slabs_cont

def powerJ (n : ℕ) (x : Lp ℝ r.mid (Clock.spaceTime n)) :=
  square n ((G23.Fields.power r.half_pos r.half_le).lift
    r.half_pos r.halfEq measurable_snd x)

theorem powerJ_cont (n : ℕ) : Continuous (r.powerJ n) :=
  (square_cont n).comp (lift_cont (G23.Fields.power r.half_pos r.half_le)
    r.half_pos r.halfEq n)

theorem powerJ_ae (n : ℕ) (x : Lp ℝ r.mid (Clock.spaceTime n)) :
    ⇑(r.powerJ n x) =ᵐ[Clock.spaceTime n] fun z => (max 0 (x z))^r.j := by
  let c := G23.Fields.power r.half_pos r.half_le
  refine (square_ae n (c.lift r.half_pos r.halfEq measurable_snd x)).trans ?_
  filter_upwards [c.lift_ae r.half_pos r.halfEq measurable_snd x] with z hz
  rw [hz]
  dsimp only [c]
  rw [G23.Fields.power_field,← sq,← Real.rpow_two,
    ← Real.rpow_mul (le_max_left (0:ℝ) (x z)),show r.j/2*2 = r.j by ring]

/-- The full, untruncated increment coefficient on the actual pair of path
spaces. The j-power is taken after adding the two densities. -/
def amplitude (n : ℕ) (x : Space × Space) : Lp ℝ r.out (Clock.spaceTime n) :=
  (G23.Fields.power r.inv_pos' r.inv_le).lift r.inv_pos' r.rootEq measurable_snd
    (r.powerJ n (r.component n x.1 + r.component n x.2) - r.powerJ n (r.component n x.1))

theorem amplitude_cont (n : ℕ) : Continuous (r.amplitude n) := by
  have u : Continuous (fun x : Space × Space => r.component n x.1) :=
    (r.component_cont n).comp continuous_fst
  have v : Continuous (fun x : Space × Space => r.component n x.2) :=
    (r.component_cont n).comp continuous_snd
  exact (lift_cont (G23.Fields.power r.inv_pos' r.inv_le) r.inv_pos' r.rootEq n).comp
    (((r.powerJ_cont n).comp (u.add v)).sub ((r.powerJ_cont n).comp u))

theorem amplitude_ae (n : ℕ) (x : Space × Space) :
    ⇑(r.amplitude n x) =ᵐ[Clock.spaceTime n] fun z =>
      (rootAmp r.α r.j (read x.1 z.1.toNNReal z.2) (read x.2 z.1.toNNReal z.2) : ℝ) := by
  let u := r.component n x.1
  let v := r.component n x.2
  let c := G23.Fields.power r.inv_pos' r.inv_le
  let d := r.powerJ n (u+v) - r.powerJ n u
  refine (c.lift_ae r.inv_pos' r.rootEq measurable_snd d).trans ?_
  filter_upwards [Lp.coeFn_sub (r.powerJ n (u+v)) (r.powerJ n u),
    r.powerJ_ae n (u+v),r.powerJ_ae n u,Lp.coeFn_add u v,
    r.component_ae n x.1,r.component_ae n x.2] with z hd hs hu ha hx hy
  change u z = _ at hx
  change v z = _ at hy
  dsimp only [c,d]
  rw [G23.Fields.power_field,hd,Pi.sub_apply,hs,hu,ha,Pi.add_apply,hx,hy]
  simp only [value,rootAmp,NNReal.coe_rpow,NNReal.coe_sub_def,NNReal.coe_add,
    max_eq_right (NNReal.coe_nonneg _),max_eq_right (add_nonneg (NNReal.coe_nonneg _)
      (NNReal.coe_nonneg _))]
  rw [max_comm]

end Range
end Slab
end SHEUnified.Group19.Triangle
end

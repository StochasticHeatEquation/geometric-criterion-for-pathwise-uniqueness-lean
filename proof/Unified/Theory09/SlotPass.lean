import Unified.Theory09.Bump

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

variable {K : ℝ → ℝ → ℝ} {B h l c η : ℝ} {φ : ℝ → ℝ} {n : ℕ}

variable {Q : Measure (Ω × ℝ)} {R V : ℝ → Ω × ℝ → ℝ} {Y Z : Ω × ℝ → ℝ} {b d : ℝ}

theorem passes.add (h : passes Q R Y) (k : passes Q V Z) :
    passes Q (fun η p => R η p + V η p) (fun p => Y p + Z p) := by
  refine ⟨fun η he => (h.1 η he).add (k.1 η he),h.2.1.add k.2.1,?_⟩
  rw [integral_add h.2.1 k.2.1]
  refine (h.2.2.add k.2.2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  exact (integral_add (h.1 η he) (k.1 η he)).symm

theorem passes.scale (h : passes Q R Y) (r : ℝ) :
    passes Q (fun η p => r * R η p) (fun p => r * Y p) := by
  refine ⟨fun η he => (h.1 η he).const_mul _,h.2.1.const_mul _,?_⟩
  simp only [integral_const_mul]
  exact h.2.2.const_mul _

theorem passes.replace (h : passes Q R Y) (hV : ∀ η, 0 < η → ∀ p, V η p = R η p) :
    passes Q V Y := by
  have he (η) (hη : 0 < η) : V η = R η := funext (hV η hη)
  refine ⟨fun η hη => (he η hη).symm ▸ h.1 η hη,h.2.1,h.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [he η hη]

def regularSlot (X : Paths.Process Ω) (w : ℝ → ℝ) (b l : ℝ) (p : Ω × ℝ) :=
  pairRead X (gapPair (ordinary w b l) b (cuspValue l)) p +
    pairRead X (gapPair (mixed w b) b (cuspSlope l)) p

def slotRate (X : Paths.Process Ω) (u : Paths.Field Ω) (h k x b d l : ℝ) (p : Ω × ℝ) :=
  (1/2:ℝ) * (regularSlot X (weight h k x) b l p +
    (-2*l*b^2)*diagonalMass u d x (weight h k x) p)

omit m in
theorem preHeat_parts (hh : 0 < h) (k x b : ℝ) (hl : 0 ≤ l)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hη : 0 < η) (X : Paths.Process Ω) (p : Ω × ℝ) :
    let w := weight h k x
    let ψ := dilate φ η
    preHeat X (gapPair (weights w) b (smoothCusp l ψ)) p =
      (1/2:ℝ) * (pairRead X (gapPair (ordinary w b l) b (smoothCusp l ψ)) p +
        pairRead X (gapPair (mixed w b) b (slope l ψ)) p +
        (-2*l*b^2)*pairRead X (gapPair (weights w) b ψ) p) := by
  intro w ψ
  obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi hη
  obtain ⟨h₃,h₄,h₅,h₆⟩ := smooth_bounds hl hc hk hn hi hη
  obtain ⟨_,_,_,_,ho,hm⟩ := jet_bounds hh k x b l
  obtain ⟨_,hB⟩ := bump_kernel hh k x b h₁ h₂
  have ha := (gap_bounded ho b h₃.measurable h₅).integrable (preState X p)
  have hb := (gap_bounded hm b h₄.measurable h₆).integrable (preState X p)
  have hd := (hB.integrable (preState X p)).const_mul (-2*l*b^2)
  unfold ψ w
  unfold preHeat heatSlot pairRead squarePair
  simp only [slot_parts hh k x b l h₁ h₂]
  erw [integral_add (ha.add hb) hd,integral_add ha hb,integral_const_mul]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem signed_slot_pass (H : Paths.PathData P F 2 μ X u) (ha : 0 < a)
    (j : ℝ) (n : ℕ) (T t : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (hd : 0 < d) (hb : b = d ∨ b = -d) (hl : 0 ≤ l)
    (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0) :
    let w := weight h k x
    passes (stopped P (shapeStop X u a j n T t))
      (fun η => preHeat X (gapPair (weights w) b (smoothCusp l (dilate φ η))))
      (slotRate X u h k x b d l) := by
  have hne : b ≠ 0 := by rcases hb with e|e <;> rw [e] <;> linarith
  have ho := ordinary_passes H ha j n T t hh k x hne hl hc hk hn hi
  have hm := mixed_passes H ha j n T t hh k x hne hl hc hk hn hi hs
  have hs' := (bump_passes H ha j n T t hh k x hd hb hc hk hn hi).1
  exact (((ho.add hm).add (hs'.scale (-2*l*b^2))).scale (1/2)).replace
    (fun η hη p => preHeat_parts hh k x b hl hc hk hn hi hη X p)

end Unified.Theory09

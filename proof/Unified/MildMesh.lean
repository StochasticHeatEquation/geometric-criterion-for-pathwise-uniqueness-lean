import Unified.MildFTC
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
variable {φ ψ : Family} {C : ℝ} {J : Test → Ω → ℝ} {a b c : ℝ≥0}

def Mesh (P : Measure Ω) (X : Paths.Process Ω) (J : Test → Ω → ℝ)
    (φ ψ : Family) (a b : ℝ≥0) (δ : ℝ) : Prop :=
  ∃ f : Test, Good f ∧ (∀ z, z.1 ∉ Ioc a b → f z = 0) ∧
    (∀ z, z.1 ∈ Ioc a b → ∃ l : ℝ≥0, a ≤ l ∧ l ≤ z.1 ∧
      (z.1:ℝ) - l ≤ δ ∧ f z = φ l z.2) ∧
    ∀ᵐ ω ∂P, ∃ d : ℝ → ℝ, IntegrableOn d (Ioc (a:ℝ) b) volume ∧
      pair (X b ω) (φ b) = pair (X a ω) (φ a) +
        (∫ s in Ioc (a:ℝ) b, d s) + J f ω ∧
      ∀ s ∈ Ioc (a:ℝ) (b:ℝ), ∃ l r : ℝ≥0, a ≤ l ∧ r ≤ b ∧
        (l:ℝ) ≤ s ∧ s ≤ (r:ℝ) ∧ (r:ℝ) - l ≤ δ ∧
        d s = 1/2 * pair (X s.toNNReal ω) (spaceDeriv φ l) + pair (X r ω) (ψ s)

theorem Operator.single (op : Operator P X T J) (h : Regular T φ ψ C)
    (hab : a ≤ b) (hb : b ≤ T) {δ : ℝ} (hd : (b:ℝ) - a ≤ δ) :
    Mesh P X J φ ψ a b δ := by
  have hf := h.test _ (time_mem (hab.trans hb))
  refine ⟨block a b (φ a),good_block _ _ hf,fun z hz => indicator_of_notMem hz _,?_,?_⟩
  · intro z hz
    exact ⟨a,le_rfl,hz.1.le,(sub_le_sub (NNReal.coe_le_coe.mpr hz.2) (le_refl (a:ℝ))).trans hd,indicator_of_mem hz _⟩
  filter_upwards [op.weak hab hb hf] with ω hw
  obtain ⟨hi,he⟩ := h.ftc (X b ω) hab hb
  refine ⟨fun s => 1/2 * drift X (φ a) ω s + pair (X b ω) (ψ s),
    (hw.1.const_mul _).add hi,?_,fun s hs => ⟨a,b,le_rfl,le_rfl,hs.1.le,hs.2,hd,rfl⟩⟩
  rw [integral_add (hw.1.const_mul _) hi, integral_const_mul,he]
  linarith [hw.2]

theorem Mesh.join (op : Operator P X T J) (hab : a ≤ b) (hbc : b ≤ c) {δ : ℝ}
    (hl : Mesh P X J φ ψ a b δ) (hr : Mesh P X J φ ψ b c δ) :
    Mesh P X J φ ψ a c δ := by
  obtain ⟨f,hf,of',if',lf⟩ := hl
  obtain ⟨g,hg,og,ig,lg⟩ := hr
  refine ⟨f+g,hf.add hg,?_,?_,?_⟩
  · intro z hz
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,mem_union,not_or] at hz
    simp [of' z hz.1,og z hz.2]
  · intro z hz
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc] at hz
    rcases hz with h|h
    · obtain ⟨l,h1,h2,h3,h4⟩ := if' z h
      exact ⟨l,h1,h2,h3,by simp [h4,og z (fun k => h.2.not_gt k.1)]⟩
    · obtain ⟨l,h1,h2,h3,h4⟩ := ig z h
      exact ⟨l,hab.trans h1,h2,h3,by simp [h4,of' z (fun k => h.1.not_ge k.2)]⟩
  filter_upwards [lf,lg,op.add hf hg] with ω hw hv hadd
  obtain ⟨d,hd,ed,rd⟩ := hw
  obtain ⟨e,he,ee,re⟩ := hv
  let q := fun s : ℝ => if s ≤ b then d s else e s
  have hl' : EqOn q d (Ioc (a:ℝ) b) := fun _ h => ite_eq_left h.2
  have hr' : EqOn q e (Ioc (b:ℝ) c) := fun _ h => ite_eq_right h.1.not_ge
  have hq := (integrableOn_congr_fun hl' measurableSet_Ioc).mpr hd
  have hq' := (integrableOn_congr_fun hr' measurableSet_Ioc).mpr he
  have hu := Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hbc)
  refine ⟨q,hu ▸ hq.union hq',?_,?_⟩
  · rw [← hu,setIntegral_union (s := Ioc (a:ℝ) b) (t := Ioc (b:ℝ) c) (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
      measurableSet_Ioc hq hq',setIntegral_congr_fun measurableSet_Ioc hl',
      setIntegral_congr_fun measurableSet_Ioc hr',hadd,Pi.add_apply,ee,ed]
    ring
  · intro s hs
    rw [← hu] at hs
    rcases hs with h|h
    · obtain ⟨l,r,h1,h2,h3,h4,h5,h6⟩ := rd s h
      exact ⟨l,r,h1,h2.trans hbc,h3,h4,h5,(hl' h).trans h6⟩
    · obtain ⟨l,r,h1,h2,h3,h4,h5,h6⟩ := re s h
      exact ⟨l,r,hab.trans h1,h2,h3,h4,h5,(hr' h).trans h6⟩

theorem Operator.mesh (op : Operator P X T J) (h : Regular T φ ψ C)
    (n : ℕ) (hab : a ≤ b) (hb : b ≤ T) :
    Mesh P X J φ ψ a b (((b:ℝ)-a)*(1/2:ℝ)^n) := by
  induction n generalizing a b with
  | zero => exact op.single h hab hb (by simp)
  | succ n ih =>
    let c := (a+b)/2
    have ha : a ≤ c := by unfold c; rw [le_div_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add le_rfl hab
    have hc : c ≤ b := by unfold c; rw [div_le_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add hab le_rfl
    refine Mesh.join op ha hc ?_ ?_
    · convert ih ha (hc.trans hb) using 1
      unfold c
      push_cast
      ring
    · convert ih hc hb using 1
      unfold c
      push_cast
      ring

end Unified.Mild

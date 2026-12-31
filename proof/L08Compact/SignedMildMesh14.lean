import L08Compact.SignedMildLinear14
import Unified.MildDynamic
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X Y : Paths.Process Ω} {J : Test → Ω → ℝ}
    {φ ψ : Family} {C : ℝ} {a b c : ℝ≥0}

def readsOn (Z : Paths.Process Ω) (ω : Ω) (φ ψ : Family) (a b : ℝ≥0)
    (δ : ℝ) (d : ℝ → ℝ) : Prop :=
  IntegrableOn d (Ioc (a:ℝ) b) volume ∧
    ∀ s ∈ Ioc (a:ℝ) (b:ℝ), ∃ l r : ℝ≥0, a ≤ l ∧ r ≤ b ∧
        (l:ℝ) ≤ s ∧ s ≤ (r:ℝ) ∧ (r:ℝ) - l ≤ δ ∧
        d s = 1/2 * pair (Z s.toNNReal ω) (spaceDeriv φ l) + pair (Z r ω) (ψ s)

def SignedMesh (P : Measure Ω) (X Y : Paths.Process Ω) (J : Test → Ω → ℝ)
    (φ ψ : Family) (a b : ℝ≥0) (δ : ℝ) : Prop :=
  ∃ f : Test, Good f ∧ (∀ z, z.1 ∉ Ioc a b → f z = 0) ∧
    (∀ z, z.1 ∈ Ioc a b → ∃ l : ℝ≥0, a ≤ l ∧ l ≤ z.1 ∧
      (z.1:ℝ) - l ≤ δ ∧ f z = φ l z.2) ∧
    ∀ᵐ ω ∂P, ∃ d e : ℝ → ℝ, readsOn X ω φ ψ a b δ d ∧ readsOn Y ω φ ψ a b δ e ∧
      pair (X b ω) (φ b) - pair (Y b ω) (φ b) =
      pair (X a ω) (φ a) - pair (Y a ω) (φ a) +
        (∫ s in Ioc (a:ℝ) b, d s) - (∫ s in Ioc (a:ℝ) b, e s) + J f ω

theorem SignedOperator.single (op : SignedOperator P X Y T J) (h : Regular T φ ψ C)
    (hab : a ≤ b) (hb : b ≤ T) {δ : ℝ} (hd : (b:ℝ) - a ≤ δ) :
    SignedMesh P X Y J φ ψ a b δ := by
  have hf := h.test _ (time_mem (hab.trans hb))
  refine ⟨block a b (φ a),good_block _ _ hf,fun z hz => indicator_of_notMem hz _,?_,?_⟩
  · intro z hz
    exact ⟨a,le_rfl,hz.1.le,(sub_le_sub (NNReal.coe_le_coe.mpr hz.2) (le_refl (a:ℝ))).trans hd,indicator_of_mem hz _⟩
  filter_upwards [op.weak hab hb hf] with ω hw
  obtain ⟨hi,he⟩ := h.ftc (X b ω) hab hb
  obtain ⟨hj,hf'⟩ := h.ftc (Y b ω) hab hb
  refine ⟨fun s => 1/2 * drift X (φ a) ω s + pair (X b ω) (ψ s),
    fun s => 1/2 * drift Y (φ a) ω s + pair (Y b ω) (ψ s),
    ⟨(hw.1.const_mul _).add hi,fun s hs => ⟨a,b,le_rfl,le_rfl,hs.1.le,hs.2,hd,rfl⟩⟩,
    ⟨(hw.2.1.const_mul _).add hj,fun s hs => ⟨a,b,le_rfl,le_rfl,hs.1.le,hs.2,hd,rfl⟩⟩,?_⟩
  rw [integral_add (hw.1.const_mul _) hi, integral_const_mul,he,
    integral_add (hw.2.1.const_mul _) hj, integral_const_mul,hf']
  linarith [hw.2.2]

private theorem join_reads {Z : Paths.Process Ω} {ω : Ω} {δ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {d e : ℝ → ℝ}
    (hd : readsOn Z ω φ ψ a b δ d) (he : readsOn Z ω φ ψ b c δ e) :
    ∃ q : ℝ → ℝ, readsOn Z ω φ ψ a c δ q ∧
      (∫ s in Ioc (a:ℝ) c, q s) =
      (∫ s in Ioc (a:ℝ) b, d s) + (∫ s in Ioc (b:ℝ) c, e s) := by
  let q := fun s : ℝ => if s ≤ b then d s else e s
  have hl' : EqOn q d (Ioc (a:ℝ) b) := fun _ h => ite_eq_left h.2
  have hr' : EqOn q e (Ioc (b:ℝ) c) := fun _ h => ite_eq_right h.1.not_ge
  have hq := (integrableOn_congr_fun hl' measurableSet_Ioc).mpr hd.1
  have hq' := (integrableOn_congr_fun hr' measurableSet_Ioc).mpr he.1
  have hu := Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hbc)
  refine ⟨q,⟨hu ▸ hq.union hq',?_⟩,?_⟩
  · intro s hs
    rw [← hu] at hs
    rcases hs with h|h
    · obtain ⟨l,r,h1,h2,h3,h4,h5,h6⟩ := hd.2 s h
      exact ⟨l,r,h1,h2.trans hbc,h3,h4,h5,(hl' h).trans h6⟩
    · obtain ⟨l,r,h1,h2,h3,h4,h5,h6⟩ := he.2 s h
      exact ⟨l,r,hab.trans h1,h2,h3,h4,h5,(hr' h).trans h6⟩
  · rw [← hu,setIntegral_union (s := Ioc (a:ℝ) b) (t := Ioc (b:ℝ) c)
      (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2) measurableSet_Ioc hq hq',
      setIntegral_congr_fun measurableSet_Ioc hl',setIntegral_congr_fun measurableSet_Ioc hr']

theorem SignedMesh.join (op : SignedOperator P X Y T J) (hab : a ≤ b) (hbc : b ≤ c) {δ : ℝ}
    (hl : SignedMesh P X Y J φ ψ a b δ) (hr : SignedMesh P X Y J φ ψ b c δ) :
    SignedMesh P X Y J φ ψ a c δ := by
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
  obtain ⟨dx,dy,hx,hy,ed⟩ := hw
  obtain ⟨ex,ey,hx',hy',ee⟩ := hv
  obtain ⟨qx,hqx,eqx⟩ := join_reads hab hbc hx hx'
  obtain ⟨qy,hqy,eqy⟩ := join_reads hab hbc hy hy'
  refine ⟨qx,qy,hqx,hqy,?_⟩
  rw [eqx,eqy,hadd,Pi.add_apply]
  linarith

theorem SignedOperator.mesh (op : SignedOperator P X Y T J) (h : Regular T φ ψ C)
    (n : ℕ) (hab : a ≤ b) (hb : b ≤ T) :
    SignedMesh P X Y J φ ψ a b (((b:ℝ)-a)*(1/2:ℝ)^n) := by
  induction n generalizing a b with
  | zero => exact op.single h hab hb (by simp)
  | succ n ih =>
    let c := (a+b)/2
    have ha : a ≤ c := by unfold c; rw [le_div_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add le_rfl hab
    have hc : c ≤ b := by unfold c; rw [div_le_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add hab le_rfl
    refine SignedMesh.join op ha hc ?_ ?_
    · convert ih ha (hc.trans hb) using 1
      unfold c
      push_cast
      ring
    · convert ih hc hb using 1
      unfold c
      push_cast
      ring

private theorem readsOn.toReads {Z : Paths.Process Ω} {ω : Ω} {δ : ℝ} {d : ℝ → ℝ}
    (hv : readsOn Z ω φ ψ 0 T δ d) :
    Reads T φ ψ (fun t => Z t ω) δ d := by
  intro s hs
  obtain ⟨l,r,_,hrt,h1,h2,h3,h4⟩ := hv.2 s (by simpa using hs)
  have hlr : l ≤ r := NNReal.coe_le_coe.mp (h1.trans h2)
  exact ⟨l,r,hlr.trans hrt,hrt,h1,h2,h3,h4⟩

theorem SignedOperator.dynamic (op : SignedOperator P X Y T J) (h : Regular T φ ψ C)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) :
    ∀ᵐ ω ∂P, IntegrableOn (rate (fun t => X t ω) φ ψ) (Ioc (0:ℝ) T) volume ∧
      IntegrableOn (rate (fun t => Y t ω) φ ψ) (Ioc (0:ℝ) T) volume ∧
      pair (X T ω) (φ T) - pair (Y T ω) (φ T) =
      pair (X 0 ω) (φ 0) - pair (Y 0 ω) (φ 0) +
        (∫ s in Ioc (0:ℝ) T, rate (fun t => X t ω) φ ψ s) -
        (∫ s in Ioc (0:ℝ) T, rate (fun t => Y t ω) φ ψ s) + J (onTime T φ) ω := by
  let δ := fun n : ℕ => ((T:ℝ) - ((0:ℝ≥0):ℝ)) * (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (T:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  choose f hf ho he hw using fun n => op.mesh h n (show (0:ℝ≥0) ≤ T from bot_le) le_rfl
  have hb (n : ℕ) (z : ℝ≥0 × ℝ) : ‖f n z‖ ≤ C := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · obtain ⟨l,_,hl,_,hx⟩ := he n z hz
      rw [hx]
      exact (h.bound _ (time_mem (hl.trans hz.2)) _).1
    · rw [ho n z hz,norm_zero]
      exact h.pos
  have hl (z : ℝ≥0 × ℝ) : Tendsto (fun n => f n z) atTop (𝓝 (onTime T φ z)) := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · choose l _ hle hδ hx using fun n => he n z hz
      have ht : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 (z.1:ℝ)) := by
        have hd' := (tendsto_const_nhds (x := (z.1:ℝ))).sub hd
        rw [sub_zero] at hd'
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' tendsto_const_nhds
          (fun n => sub_le_comm.mp (hδ n)) (fun n => hle n)
      rw [onTime,indicator_of_mem hz]
      simp_rw [hx]
      exact (h.time _ (time_mem hz.2) z.2).continuousAt.tendsto.comp ht
    · simp only [fun n => ho n z hz,onTime,indicator_of_notMem hz]
      exact tendsto_const_nhds
  have hg : Good (onTime T φ) := ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1)
    (tendsto_pi_nhds.mpr hl),C,fun z => le_of_tendsto' (hl z).norm (fun n => hb n z)⟩
  obtain ⟨k,hk,hj⟩ := (op.limit (fun n => (hf n).1) hb hg hl).exists_seq_tendsto_ae
  filter_upwards [hc,hc',hj,ae_all_iff.mpr hw] with ω hy hy' hω ha
  choose d e hx hg eq using ha
  have hi' (n) : IntegrableOn (d n) (Ioc (0:ℝ) T) volume := by simpa using (hx n).1
  have hj' (n) : IntegrableOn (e n) (Ioc (0:ℝ) T) volume := by simpa using (hg n).1
  obtain ⟨hit,ht⟩ := drift_limit h hy hd hi' (fun n => (hx n).toReads)
  obtain ⟨hjt,ht'⟩ := drift_limit h hy' hd hj' (fun n => (hg n).toReads)
  refine ⟨hit,hjt,?_⟩
  have ht'' := ((((tendsto_const_nhds (x := pair (X 0 ω) (φ 0) - pair (Y 0 ω) (φ 0))).add
    (ht.comp hk.tendsto_atTop)).sub (ht'.comp hk.tendsto_atTop))).add hω
  refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_
  apply ht''.congr'
  filter_upwards with n
  simpa [Function.comp_def] using (eq (k n)).symm

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.SignedOperator.dynamic

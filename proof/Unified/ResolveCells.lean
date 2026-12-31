import Unified.ResolveStability
import Unified.ResolveInfinite
import Unified.ResolveSelect

/-! A countable cover where all realizable discounted expectations have
small oscillation. The mass levels only occur in this cover. The same
scalar representative will serve starts of unbounded random mass. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Shift

universe v

def Possible (p : Parameters) (f : Probe) (l : ℝ) (S : Set State) (x : ℝ) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (ξ : Ω → State) (X : Paths.Process Ω) (u : Paths.Field Ω),
    IsProbabilityMeasure P ∧ F.IsComplete P ∧ F.IsRightContinuous ∧
    Evolution p P F ξ X u ∧ (∀ ω, ξ ω ∈ S) ∧ x = total P X f l

variable {p : Parameters} {f : Probe} {l ε : ℝ}

theorem possible_bounds (hl : 1 ≤ l) (S : Set State) (x : ℝ) (h : Possible.{v} p f l S x) :
    x ∈ Icc 0 1 := by
  obtain ⟨Ω,m,P,F,ξ,X,u,hP,_,_,h,_,rfl⟩ := h
  exact total_bounds h.paths f hl

private theorem horizon (hl : 1 ≤ l) (hε : 0 < ε) :
    ∃ T : ℝ≥0, 0 < T ∧ exp (-l*T) ≤ ε := by
  let T := (ε⁻¹).toNNReal
  have ht : (T:ℝ) = ε⁻¹ := coe_toNNReal _ (by positivity)
  refine ⟨T,toNNReal_pos.mpr (by positivity),?_⟩
  rw [neg_mul,exp_neg,ht]
  refine inv_le_of_inv_le₀ hε ?_
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ ε⁻¹) hl).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

private theorem cell_error (f : Probe) (hl : 1 ≤ l) (hε : 0 < ε)
    {η E P Q x y} (hη : η = ε/(8*(f.mass+1))) (hE : 0 ≤ E)
    (he : E ≤ ε/8) (hx : x - f.result P ≤ E/l) (hy : 0 ≤ y - f.result Q)
    (h : level P Q η f ≤ (E + 2*(ε/8))/l) : x - y ≤ ε := by
  have hf := f.mass_nonneg
  have hp : 0 < η := by rw [hη]; positivity
  have hk : penalty η f.mass ≤ ε/8 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self (f.mass+1) (exp_pos _).le) hp.le).trans_eq ?_
    rw [hη]
    field_simp
  unfold level diff at h
  linarith only [hx,hy,h,hk,he,hε, div_le_self hE hl,
    div_le_self (show 0 ≤ E+2*(ε/8) by positivity) hl]

private theorem bounded_cells (p : Parameters) (f : Probe) (hl : 1 ≤ l) (hε : 0 < ε)
    (L : ℕ) :
    ∃ U : ℕ → Set State, (∀ n, MeasurableSet (U n)) ∧
      (∀ μ : State, (μ.mass : ℝ) ≤ L → ∃ n, μ ∈ U n) ∧
      ∀ n x y, Possible.{v} p f l (U n) x → Possible.{v} p f l (U n) y → x-y ≤ ε := by
  have hδ : 0 < ε/8 := by positivity
  obtain ⟨T,ht,ht'⟩ := horizon hl hδ
  obtain ⟨B,hB,hb⟩ := uniform_bound.{v} p ht L
  have hf := f.mass_nonneg
  let η := ε/(8*(f.mass+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨U,hu,hc,he⟩ := stability p hl (exp_pos (-l*T)).le
    (by positivity : 0 ≤ (T:ℝ)+B.toReal) hη hδ
  refine ⟨fun n => U n ∩ {μ | (μ.mass : ℝ) ≤ L},
    fun n => (hu n).inter (measurableSet_le Clock.measurable_mass measurable_const),?_,?_⟩
  · intro μ hm
    obtain ⟨n,hn⟩ := hc μ
    exact ⟨n,hn,hm⟩
  intro n x y hx hy
  obtain ⟨Ω,m,P,F,ξ,X,u,hP,hF,hF',h,hs,rfl⟩ := hx
  obtain ⟨Δ,m',Q,G,ζ,Y,z,hQ,hG,hG',k,hs',rfl⟩ := hy
  have hm : Bounded ξ P L := ae_of_all _ fun ω => (hs ω).2
  have hm' : Bounded ζ Q L := ae_of_all _ fun ω => (hs' ω).2
  have hξ := h.paths.initial_measurable.mono (F.le _) le_rfl
  have hζ := k.paths.initial_measurable.mono (G.le _) le_rfl
  have hx := (h.paths.adapted T).mono (F.le _) le_rfl
  have hy := (k.paths.adapted T).mono (G.le _) le_rfl
  have : IsProbabilityMeasure (P.map ξ) := ⟨by rw [Measure.map_apply hξ .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map ζ) := ⟨by rw [Measure.map_apply hζ .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (P.map (X T)) := ⟨by rw [Measure.map_apply hx .univ,preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (Q.map (Y T)) := ⟨by rw [Measure.map_apply hy .univ,preimage_univ,measure_univ]⟩
  have hl' := zero_lt_one.trans_le hl
  have hq := (p.hqa.trans_le p.ha').le
  have hj := p.hj.trans p.hjq.le
  refine cell_error f hl hε (η:=η) rfl (exp_pos _).le ht' (total_tail h.paths f hl T).2
    (total_tail k.paths f hl T).1 ?_
  exact he n (occupancy_mass h.paths hl T)
    (h.tilt.generator h.paths h.fixed p.ha p.ha' p.hj p.hjq.le hq (h.uniform_moments hm) ht hl')
    (k.tilt.generator k.paths k.fixed p.ha p.ha' p.hj p.hjq.le hq (k.uniform_moments hm') ht hl')
    (occupation_envelope h.paths h.fixed hl'.le hj hB (hb h hm))
    (occupation_envelope k.paths k.fixed hl'.le hj hB (hb k hm'))
    ((ae_map_iff hξ.aemeasurable (hu n)).mpr (ae_of_all _ fun ω => (hs ω).1))
    ((ae_map_iff hζ.aemeasurable (hu n)).mpr (ae_of_all _ fun ω => (hs' ω).1)) f

theorem cells (p : Parameters) (f : Probe) (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℕ → Set State, (∀ n, MeasurableSet (S n)) ∧ (∀ μ, ∃ n, μ ∈ S n) ∧
      ∀ n x y, Possible.{v} p f l (S n) x → Possible.{v} p f l (S n) y → x-y ≤ ε := by
  choose U hm hc he using bounded_cells.{v} p f hl hε
  let e := Nat.pairEquiv.symm
  refine ⟨fun n => U (e n).1 (e n).2,fun _ => hm _ _,?_,fun _ => he _ _⟩
  intro μ
  obtain ⟨k,hk⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨n,hn⟩ := hc k μ hk.le
  exact ⟨e.symm (k,n),by simpa only [Equiv.apply_symm_apply]⟩

end Unified.Resolve

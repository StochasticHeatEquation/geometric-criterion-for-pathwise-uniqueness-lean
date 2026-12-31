import MPBisect
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP.Shared
open OrderChain.Rank (H)
open Refinement Refinement.Cross
open AnyRank.MP
set_option maxHeartbeats 1200000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R}
  {c k : Fin R.width → Time P} {v : Ω → H}

def Active (p : Sample R P F s t) (r : ℝ) (j : ℕ) :=
  j < p.N ∧ r ∈ Ioc (p.time j:ℝ) (p.time (j+1):ℝ)

lemma input_read (p : Sample R P F s t) (i : Fin R.width) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      ((¬ ∃ j, Active p r j) → input p i r ω = 0) ∧
      ∀ j, Active p r j → input p i r ω = p.b j i ω := by
  let f := fun j => slab (p.time j) (p.time (j+1)) ((p.mem j i).toLp _)
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range p.N) f, ae_all_iff.mpr fun j =>
    slab_ae (p.time j) (p.time (j+1)) ((p.mem j i).toLp _)] with r hr he
  have off (j : ℕ) (hj : j < p.N) (hn : ¬ Active p r j) : f j r = 0 := by
    unfold f
    rw [he j]
    exact indicator_of_notMem (fun h => hn ⟨hj,h⟩) _
  have zero (hn : ¬ ∃ j, Active p r j) : input p i r = 0 := by
    change (∑ j ∈ Finset.range p.N, f j) r = _
    rw [hr]
    exact Finset.sum_eq_zero fun j hj => off j (Finset.mem_range.mp hj) (fun h => hn ⟨j,h⟩)
  have on' (j : ℕ) (hj : Active p r j) : input p i r = (p.mem j i).toLp _ := by
    change (∑ j ∈ Finset.range p.N, f j) r = _
    rw [hr,Finset.sum_eq_single j]
    · change f j r = _
      unfold f
      rw [he j,indicator_of_mem hj.2]
    · intro l hl hne
      apply off l (Finset.mem_range.mp hl)
      intro ha
      rcases lt_or_gt_of_ne hne with h|h
      · exact not_lt_of_ge (ha.2.2.trans (NNReal.coe_le_coe.mpr (p.mono h))) hj.2.1
      exact not_lt_of_ge (hj.2.2.trans (NNReal.coe_le_coe.mpr (p.mono h))) ha.2.1
    exact fun hn => (hn (Finset.mem_range.mpr hj.1)).elim
  filter_upwards [Lp.coeFn_zero H 2 P,ae_all_iff.mpr fun j => (p.mem j i).coeFn_toLp] with ω hz hw
  exact ⟨fun h => by rw [zero h]; exact hz,fun j hj => by rw [on' j hj]; exact hw j⟩

def Cut (x y : H) (r a ε : ℝ) :=
  (x = y ∨ x = 0) ∧ (r ≤ a → x = y) ∧ (a + ε < r → x = 0)

variable (σ : Ω → ℝ≥0) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))

lemma cut_read (p : Sample R P F s t) (i : Fin R.width) {ε : ℝ} (hp : MeshBound p ε) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      Cut (input (cutSample σ p hσ) i r ω) (input p i r ω) r (σ ω) ε := by
  filter_upwards [input_read (cutSample σ p hσ) i,input_read p i] with r hc hr
  filter_upwards [hc,hr] with ω hw h
  by_cases hact : ∃ j, Active p r j
  · obtain ⟨j,hj⟩ := hact
    rw [hw.2 j hj,h.2 j hj]
    change Cut ({z | p.time j < σ z}.indicator (p.b j i) ω) _ _ _ _
    by_cases hl : p.time j < σ ω
    · rw [indicator_of_mem (show ω ∈ {z | p.time j < σ z} from hl)]
      refine ⟨.inl rfl,fun _ => rfl,?_⟩
      intro ha
      linarith [hp j hj.1,hj.2.2,NNReal.coe_lt_coe.mpr hl]
    rw [indicator_of_notMem (show ω ∉ {z | p.time j < σ z} from hl)]
    exact ⟨.inr rfl,fun hle => (hl (NNReal.coe_lt_coe.mp (hj.2.1.trans_le hle))).elim,fun _ => rfl⟩
  rw [hw.1 hact,h.1 hact]
  exact ⟨.inl rfl,fun _ => rfl,fun _ => rfl⟩

#print axioms cut_read
end AnyRank.MP.Shared

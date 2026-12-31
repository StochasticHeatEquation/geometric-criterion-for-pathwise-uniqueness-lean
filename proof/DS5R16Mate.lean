import DS5R16Down
import DS5R16Channel

/-! Both directions are exact on the actual recorded space. The extension
    is the identity when the isolation test fails. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Trace

def sends (b c : Switch W) :=
  ∀ p ∈ W.carrier, p ∈ b.L → b.φ p ∈ c.L ∧ c.φ (b.φ p) = p

def usable (W : Window a) := N a ⁻¹' ready W

theorem ready_ae (W : Window a) : ∀ᵐ x ∂probLaw a, x ∈ usable W := ready_full W

theorem Switch.apply_twice {b c : Switch W} (eq : sends b c)
    (x : ready W) (hx : x.val ∈ b.region) :
    (b.apply x).val ∈ c.region ∧ c.apply (b.apply x) = x := by
  let p := selector x.val W.carrier
  have u : Solo W x.val p := actual_solo (x:=x) hx.1
  have v := u.move (b.into p u.1 hx.2) (b.time p)
  have step : (b.apply x).val = replace x.val p (b.φ p) := by
    rw [Switch.apply,dif_pos hx]
  have vc : Solo W (b.apply x).val (b.φ p) := step.symm ▸ v
  obtain ⟨go,back⟩ := eq p u.1 hx.2
  have hit : (b.apply x).val ∈ c.region := ⟨vc.ne,by rw [vc.select]; exact go⟩
  refine ⟨hit,Subtype.ext ?_⟩
  have move : (c.apply (b.apply x)).val = replace (b.apply x).val (b.φ p) p := by
    rw [Switch.apply,dif_pos hit]
    change replace (b.apply x).val (selector (b.apply x).val W.carrier)
      (c.φ (selector (b.apply x).val W.carrier)) = _
    rw [vc.select,back]
  rw [move]
  have inv := replace_id vc.2.1 p
  have inv' := replace_id u.2.1 (b.φ p)
  rw [← step] at inv'
  rw [inv'] at inv
  ext B mb
  have h := congrArg (fun ν : Input => ν B) inv
  simp only [Measure.add_apply] at h
  exact (ENNReal.add_left_inj (measure_ne_top (Measure.dirac (b.φ p)) B)).mp h

theorem Switch.mates {b c : Switch W} (eq : sends b c)
    (x : Sample a) (hx : x ∈ b.active) :
    c.transform (b.transform x) = x ∧
      (b.transform x ∈ c.active ∨ b.transform x ∉ usable W) := by
  change DS5.Trace.extend c.apply (DS5.Trace.extend b.apply (N a x)) = N a x ∧
    (DS5.Trace.extend b.apply (N a x) ∈ c.region ∨
        DS5.Trace.extend b.apply (N a x) ∉ ready W)
  by_cases h : N a x ∈ ready W
  · let y : ready W := ⟨N a x,h⟩
    obtain ⟨active,twice⟩ := Switch.apply_twice eq y hx
    have inS : DS5.Trace.extend b.apply (N a x) ∈ ready W := by
      rw [DS5.Trace.extend,dif_pos h]
      exact (b.apply y).property
    rw [DS5.Trace.extend,dif_pos inS]
    simp only [DS5.Trace.extend,dif_pos h]
    exact ⟨congrArg Subtype.val twice,Or.inl active⟩
  simp [DS5.Trace.extend,h]

variable {ε d : ℝ} {T : Set ℝ≥0} {X : Set ℝ}
  (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d)) (he : 0 < ε) (hd : 0 < d)

theorem rising : sends (up W box he hd) (down W box he hd) := by
  intro p hp lo
  rw [box] at hp
  exact return_point he hd hp.2.2 lo

theorem falling : sends (down W box he hd) (up W box he hd) := by
  intro p hp hi
  rw [box] at hp
  exact (send_point he hd hp.2.2 hi).2

#print axioms Switch.mates
#print axioms rising
#print axioms falling
end DS5.Push

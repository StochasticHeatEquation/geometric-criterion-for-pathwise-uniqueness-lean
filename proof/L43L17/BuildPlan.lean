import L43L17.Closed
import Unified.Theory07.SwitchBoundary
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Theory07.Killing Unified.DotTakeover.L44 SHEUnified.R2
namespace DS5.RealRows.Same43
set_option maxHeartbeats 2400000
universe u
variable {Ω : Type u} {K q : ℝ} {j i : ℕ} {t r : ℝ≥0} {p : Origin Ω K q j} {y : ℝ}

def slab (p : Origin Ω K q j) (i : ℕ) : Stage :=
  ⟨edge p i,edge p (i-1)-edge p i,(p.x-radius K q i,p.x+radius K q i)⟩

theorem slab_last (p : Origin Ω K q j) (i : ℕ) :
    (slab p i).last = edge p (i-1) := by
  have h : edge p i ≤ edge p (i-1) := cut_anti _ _ (Nat.sub_le i 1)
  exact add_tsub_cancel_of_le h

theorem slab_ball :
    y ∈ (openInterval (slab p i).domain).V ↔ |y-p.x| < radius K q i := by
  change p.x-radius K q i < y ∧ y < p.x+radius K q i ↔ _
  rw [abs_lt]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem slab_fit (p : Origin Ω K q j) (hq : 2 < q) (hi : i ∈ Finset.Icc 1 j)
    (he : edge p i < edge p (i-1)) : Fits (sealed p) (slab p i) := by
  constructor
  · intro x hx
    apply slab_ball.mpr
    have h := (Finset.mem_Icc.mp hi).2
    exact hx i hi (by rw [closed_eq h (edge_lt p h he)]; exact ⟨le_rfl,he.le⟩)
  intro t ht y
  rw [slab_last] at ht
  exact (edge_open p hq hi he ht).trans slab_ball.symm

theorem stages [MeasurableSpace Ω] (p : Origin Ω K q j) (hq : 2 < q) :
    ∃ l, Plan (sealed p) l (2-p.t) ∧ ∀ z ∈ l, z.domain.1 < z.domain.2 := by
  have go (n : ℕ) :
      ∃ l, Plan (sealed p) l (edge p (j-n)) ∧ ∀ z ∈ l, z.domain.1 < z.domain.2 := by
    induction n with
    | zero =>
      refine ⟨[],?_,by simp⟩
      rw [Nat.sub_zero,edge,cut_start]
      exact Plan.start
    | succ n ih =>
      obtain ⟨l,hpl,hgood⟩ := ih
      let i := j-n
      have eq : j-(n+1) = i-1 := by dsimp [i]; omega
      rw [eq]
      have he : edge p i ≤ edge p (i-1) := cut_anti _ _ (Nat.sub_le i 1)
      rcases he.eq_or_lt with h|h
      · exact ⟨l,h ▸ (show Plan (sealed p) l (edge p i) from hpl),hgood⟩
      have hi : i ∈ Finset.Icc 1 j := by
        have hne : i ≠ 0 := by intro hz; simp [hz] at h
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,Nat.sub_le _ _⟩
      refine ⟨slab p i::l,?_,?_⟩
      · rw [← slab_last p i]
        exact Plan.next hpl (tsub_pos_of_lt h) (slab_fit p hq hi h)
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        change p.x-radius K q i < p.x+radius K q i
        linarith [radius_pos p.hk q i]
      exact hgood z hz
  obtain ⟨l,hl,hg⟩ := go j
  have hu : ((2-p.t:ℝ≥0) : ℝ) ≤ v j 0 := by
    rw [NNReal.coe_sub p.time]
    have h := p.tx.1
    have H := p.small
    unfold v
    have hz : s 0 = 1 := by simp [s]
    rw [hz]
    norm_num
    linarith
  have hf : edge p (j-j) = 2-p.t := by simp [edge,cut,min_eq_left hu]
  rw [hf] at hl
  exact ⟨l,hl,hg⟩

end DS5.RealRows.Same43

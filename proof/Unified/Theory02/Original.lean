import Unified.Theory02.Block

noncomputable section
open MeasureTheory Real
namespace Unified.Theory02.Source

theorem constants :
    Grid.Inside Grid.piGrid π ∧ Grid.Inside Grid.rootPi (√π) := by
  have h := Radical.bounds
  have h₁ := pow_le_pow_left₀ (by positivity) h.1 2
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg π) h.2 2
  rw [Real.sq_sqrt pi_pos.le] at h₁ h₂
  have hπ : Grid.piGrid =
      ⟨84697170390693080676774248196214871167529695045294340224650723654144,
       84697170390693080676774248196214871167529695045294340224650723654464⟩ := by
    decide +kernel
  rw [hπ]
  unfold Grid.Inside
  refine ⟨⟨le_trans ?_ h₁, h₂.trans ?_⟩, ⟨le_trans ?_ h.1, h.2.trans ?_⟩⟩ <;>
    norm_num [Grid.rootPi, Radical.bot, Radical.den]

theorem packed_eq {o : Occurrence} (ho : o ∈ records) :
    o.data.packed.coeff = o.data.row := by
  funext i
  unfold Packed.coeff Record.row
  rw [(blockColumns ho).2.1.exactCol i]

/-- The projection to the five relevant coordinates of cert-data.
All other columns have identically zero coefficients in this family. -/
def coordinates (n : ℝ → ℝ) (μ : Measure ℝ) : Row := fun i =>
  if i = 0 then 1 else
  if i = 5 then ∫ x, n x ^ 2 else
  if i = 6 then energy ell μ else
  if i = 9 then ∫ x, test 0 x ∂μ else
  if i = 11 then ∫ x, test 2 x ∂μ else 0

theorem integralSupport {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℝ → ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x))) :
    ∀ o ∈ records,
      evalRow o.data.packed.coeff (coordinates n μ) =
        evalRow o.data.row (coordinates n μ) ∧
      evalRow o.data.packed.coeff (coordinates n μ) ≤ 0 := by
  intro o ho
  rw [packed_eq ho]
  exact ⟨rfl, blockSupport hn hn0 hμ (by simp [coordinates]) (by simp [coordinates])
    (by simp [coordinates]) (by simp [coordinates]) (by simp [coordinates]) o ho⟩

/-- The original first row with the four explicit integer multipliers. -/
theorem firstIntegral {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℝ → ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x))) :
    2054977010862*(∫ x, test 0 x ∂μ) + 428681826596*(∫ x, test 2 x ∂μ) ≤
      783544227792 + 2199023255552*energy ell μ := by
  let o : Occurrence :=
      ⟨53,1,115,-1,243,1,0,1673,1714,"40qkpukryu16YWpfdlvZ59YVvbgxgu4BjqYVcWaV1",2⟩
  have hm : o ∈ records := List.mem_cons_self
  have h := integralSupport hn hn0 hμ o hm
  have he : evalRow row243.row (coordinates n μ) ≤ 0 := h.1.ge.trans h.2
  let c : Row := fun i => col 9 2054977010862 i + col 11 428681826596 i -
      col 0 783544227792 i - col 6 2199023255552 i
  have hr : row243.row = c := by
    have t := firstValues.2.2.2
    funext i
    unfold Record.row
    by_cases h0 : i = 0
    · subst i; rw [t.1]; norm_num [c,col]
    by_cases h6 : i = 6
    · subst i; rw [t.2.1]; norm_num [c,col]
    by_cases h9 : i = 9
    · subst i; rw [t.2.2.1]; norm_num [c,col]
    by_cases h11 : i = 11
    · subst i; rw [t.2.2.2.1]; norm_num [c,col]
    rw [t.2.2.2.2 i h0 h6 h9 h11]
    simp [c,col,Ne.symm h0,Ne.symm h6,Ne.symm h9,Ne.symm h11]
  rw [hr] at he
  simp only [evalRow, c, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, evalCol] at he
  simp [coordinates] at he
  linarith

#check firstIntegral
#check integralSupport
#print axioms constants
#print axioms integralSupport
#print axioms firstIntegral
end Unified.Theory02.Source

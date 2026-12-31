import Unified.Theory02.Archive

noncomputable section
open MeasureTheory Real
namespace Unified.Theory02.Source

theorem kinds :
    (records.filter (fun o => o.data.useK)).length = 172 ∧
    (records.filter (fun o => !o.data.useK)).length = 155 := by
  decide +kernel

/-- The integer lower endpoint, interval, exact analytic expression and
original row are all evaluated at the same block-four choice and column. -/
theorem blockColumns {o : Occurrence} (ho : o ∈ records) :
    o.Linked ∧ o.data.Verified ∧
    Grid.Exact o.data.useK o.data.pair.1 o.data.pair.2 (Grid.values o.data) ∧
    ∀ h : Fin 19,
      signed 320 o.data.packed.lowers h.val = (Grid.interval o.data h).lo ∧
      o.data.row h ≤ (2:ℝ)^(42-o.shift) * ((Grid.interval o.data h).lo / 2^224 : ℝ) ∧
      Grid.Inside (Grid.interval o.data h) (o.data.target h) := by
  have hl := linked o ho
  obtain ⟨v,c⟩ := catalogue_sound o.data (Occurrence.mem hl)
  obtain ⟨ex, he⟩ := Grid.grid_sound c
  refine ⟨hl,v,ex,fun h => ⟨(he h).1,?_,(he h).2⟩⟩
  have hs : o.shift = o.data.shift := hl.2.2.2.2.2.2.2.2.1
  rw [hs, ← v.spec.2.2.2, ← (he h).1]
  exact (v.columns h).1

def active (i : Fin 19) : Prop := i = 0 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 11
instance (i : Fin 19) : Decidable (active i) := by unfold active; infer_instance

theorem unused (r : Record) {i : Fin 19} (hi : ¬active i) : r.row i = 0 := by
  simp only [active, not_or] at hi
  have h : i ≠ height r.useK := by
    unfold height
    split
    · exact hi.2.2.1
    · exact hi.2.1
  simp [Record.row, Record.raw, hi.1, h, hi.2.2.2.1, hi.2.2.2.2]

/-- No sign or size assumptions are required on the fourteen unused coordinates. -/
theorem blockSupport {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℝ → ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    {Y : Row} (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy ell μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ) :
    ∀ o ∈ records, evalRow o.data.row Y ≤ 0 := by
  let Z : Row := fun i => if active i then Y i else 0
  have z0 : Z 0 = 1 := by simpa [Z,active] using h0
  have zD : Z 5 = ∫ x, n x ^ 2 := by simpa [Z,active] using hD
  have zC : Z 6 = energy ell μ := by simpa [Z,active] using hC
  have zG : Z 9 = ∫ x, test 0 x ∂μ := by simpa [Z,active] using hG
  have zT : Z 11 = ∫ x, test 2 x ∂μ := by simpa [Z,active] using hT
  have hz : ∀ i, 0 ≤ Z i := by
    intro i
    by_cases hi : active i
    · rcases hi with rfl | rfl | rfl | rfl | rfl
      · rw [z0]; norm_num
      · rw [zD]; exact integral_nonneg (fun _ => sq_nonneg _)
      · rw [zC]; exact integral_nonneg (fun _ => integral_nonneg (fun _ => (exp_pos _).le))
      · rw [zG]; exact integral_nonneg (fun x => by simp [test]; positivity)
      · rw [zT]; exact integral_nonneg (fun x => by unfold test; positivity)
    · simp [Z,hi]
  intro o ho
  have he : evalRow o.data.row Y = evalRow o.data.row Z := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : active i
    · simp [Z,hi]
    · simp [unused o.data hi]
  rw [he]
  exact (blockColumns ho).2.1.nonpos hn hn0 hμ hz z0 zD zC zG zT

#check blockColumns
#check blockSupport
#print axioms kinds
#print axioms blockColumns
#print axioms blockSupport
end Unified.Theory02.Source

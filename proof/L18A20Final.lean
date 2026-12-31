import L18A20Direct
import L18A20Consumer

noncomputable section
namespace L18Link19
open CertPaper CertOrdered CertAmp CertTree CertConversion SHEUnified.R1
open MeasureTheory Unified.Theory07 SHEUnified.Group24 Unified.Theory06

/-- No remaining hypothesis. The table, analytic rows and controls are unnecessary
    for the exact same-record amplitude, line and interval proof. -/
theorem frozen_contents (i : Fin 35) (q : Panels) :
    Nonempty (L29Dual.Contents (bands19 streams_direct) (base (decodedBox streams_direct i))
      (treeFor (decodedBox streams_direct i) q)) :=
  literal_contents streams_direct (in_payload streams_direct i) q

theorem frozen_visits (i : Fin 35) (q : Panels) :
    Direct.actualPanel (decodedBox streams_direct i) q (treeFor (decodedBox streams_direct i) q) :=
  addresses (streams_direct.streams _ (in_payload streams_direct i)) q

/-- With only the analytic interpretation of the columns, all replay obligations
    at all densities follow from the archived five-test proof's stream evidence. -/
theorem frozen_replay (columns : Direct.RowInputs) (i : Fin 35)
    {x β : ℝ} (h : CertSign.InBox (CertBoxes.box i) x β) {n : ℝ → ℝ}
    (hn : Density n) (hm : Integrable (fun t => n t*t^2)) :
    V19Row.packedPanels (R7Support.vec n β) (treeFor (decodedBox streams_direct i)) := by
  have valid := Direct.baseValid streams_direct support_direct columns i hn hm (β := β)
    (by unfold L29Rows.bottom; linarith [h.2.2.1])
    (by unfold L29Rows.top; linarith [h.2.2.2])
  exact fun q => Direct.actualReplay streams_direct (in_payload streams_direct i) valid
    (frozen_visits i q)

/-- The premise is exactly the low-memory projection of the old control field. -/
theorem consume_controls (c : ScalarControls) (g : Direct.Producers streams_direct) : EndGoal :=
  Direct.old_package streams_direct support_direct c g

theorem consume_data (d : DataSet) (g : Direct.Producers streams_direct) : EndGoal :=
  consumer d g

#print axioms frozen_contents
#print axioms frozen_visits
#print axioms frozen_replay
#print axioms consume_controls
#print axioms consume_data
end L18Link19
end

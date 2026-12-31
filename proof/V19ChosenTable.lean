import SHEUnified.R1.MatrixTable
import Unified.Joint104.ReadTable
noncomputable section
namespace V19Receipt
open Joint104.Literal Unified.Local19
def table : TableArray ℤ := fun i v x b k =>
  Table.atIndex (Table.panels[i.val]?.getD []) (Table.index v x b k)
end V19Receipt

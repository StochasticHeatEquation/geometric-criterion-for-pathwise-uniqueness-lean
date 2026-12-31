import L06FastSeriesV5
import V19Fast42
namespace V19Receipt
theorem fast42_actual : Fast42 := fun y => L06Fast.fast_series y 42 le_rfl
#check fast42_actual
#print axioms fast42_actual
end V19Receipt

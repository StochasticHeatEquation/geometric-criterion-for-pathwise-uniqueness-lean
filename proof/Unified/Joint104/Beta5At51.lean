import Unified.Joint104.Beta5At51Rows0
import Unified.Joint104.Beta5At51Rows10
import Unified.Joint104.Beta5At51Rows20
import Unified.Joint104.Beta5At51Rows30
import Unified.Joint104.Beta5At51Rows40
import Unified.Joint104.Beta5At51Rows50
import Unified.Joint104.Beta5At51Rows60
import Unified.Joint104.Beta5At51Side0
import Unified.Joint104.Beta5At51Side1

namespace Joint104.Literal.Parameter.Beta5At51
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

noncomputable def values := [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69]
theorem generated : Parameter.Batch cfg Local.inputs[4] tensor 0 values (box5.nx*box5.nb) :=
  Parameter.combine dot0 (Parameter.combine dot2 (Parameter.combine dot4 (Parameter.combine dot6 (Parameter.combine dot8 (Parameter.combine dot10 (Parameter.combine dot12 (Parameter.combine dot14 (Parameter.combine dot16 (Parameter.combine dot18 (Parameter.combine dot20 (Parameter.combine dot22 (Parameter.combine dot24 (Parameter.combine dot26 (Parameter.combine dot28 (Parameter.combine dot30 (Parameter.combine dot32 (Parameter.combine dot34 (Parameter.combine dot36 (Parameter.combine dot38 (Parameter.combine dot40 (Parameter.combine dot42 (Parameter.combine dot44 (Parameter.combine dot46 (Parameter.combine dot48 (Parameter.combine dot50 (Parameter.combine dot52 (Parameter.combine dot54 (Parameter.combine dot56 (Parameter.combine dot58 (Parameter.combine dot60 (Parameter.combine dot62 (Parameter.combine dot64 (Parameter.combine dot66 (dot68))))))))))))))))))))))))))))))))))

theorem children : ∀ j < 15,
    Terminal box5 51 0 j (scalarChild box5 true false (project j root)) Joint104.Leaves.leaf8_19 ∧
    Terminal box5 51 1 j (scalarChild box5 true true (project j root)) Joint104.Leaves.leaf8_20 :=
  both wellFormed end0 end1
#print axioms generated
#print axioms children
#print axioms conversion
end Joint104.Literal.Parameter.Beta5At51

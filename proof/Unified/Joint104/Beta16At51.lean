import Unified.Joint104.Beta16At51Rows0
import Unified.Joint104.Beta16At51Rows10
import Unified.Joint104.Beta16At51Rows20
import Unified.Joint104.Beta16At51Rows30
import Unified.Joint104.Beta16At51Rows40
import Unified.Joint104.Beta16At51Rows50
import Unified.Joint104.Beta16At51Rows60
import Unified.Joint104.Beta16At51Rows70
import Unified.Joint104.Beta16At51Rows80
import Unified.Joint104.Beta16At51Rows90
import Unified.Joint104.Beta16At51Side0
import Unified.Joint104.Beta16At51Side1

namespace Joint104.Literal.Parameter.Beta16At51
open Nonzero Lanes
set_option maxHeartbeats 300000000
set_option maxRecDepth 65536

noncomputable def values := [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,v44,v45,v46,v47,v48,v49,v50,v51,v52,v53,v54,v55,v56,v57,v58,v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95]
theorem generated : Parameter.Batch cfg Local.inputs[14] tensor 0 values (box16.nx*box16.nb) :=
  Parameter.combine dot0 (Parameter.combine dot2 (Parameter.combine dot4 (Parameter.combine dot6 (Parameter.combine dot8 (Parameter.combine dot10 (Parameter.combine dot12 (Parameter.combine dot14 (Parameter.combine dot16 (Parameter.combine dot18 (Parameter.combine dot20 (Parameter.combine dot22 (Parameter.combine dot24 (Parameter.combine dot26 (Parameter.combine dot28 (Parameter.combine dot30 (Parameter.combine dot32 (Parameter.combine dot34 (Parameter.combine dot36 (Parameter.combine dot38 (Parameter.combine dot40 (Parameter.combine dot42 (Parameter.combine dot44 (Parameter.combine dot46 (Parameter.combine dot48 (Parameter.combine dot50 (Parameter.combine dot52 (Parameter.combine dot54 (Parameter.combine dot56 (Parameter.combine dot58 (Parameter.combine dot60 (Parameter.combine dot62 (Parameter.combine dot64 (Parameter.combine dot66 (Parameter.combine dot68 (Parameter.combine dot70 (Parameter.combine dot72 (Parameter.combine dot74 (Parameter.combine dot76 (Parameter.combine dot78 (Parameter.combine dot80 (Parameter.combine dot82 (Parameter.combine dot84 (Parameter.combine dot86 (Parameter.combine dot88 (Parameter.combine dot90 (Parameter.combine dot92 (dot94)))))))))))))))))))))))))))))))))))))))))))))))

theorem children : ∀ j < 15,
    Terminal box16 51 0 j (scalarChild box16 true false (project j root)) Joint104.Leaves.leaf26_11 ∧
    Terminal box16 51 1 j (scalarChild box16 true true (project j root)) Joint104.Leaves.leaf26_12 :=
  both wellFormed end0 end1
#print axioms generated
#print axioms children
#print axioms conversion
end Joint104.Literal.Parameter.Beta16At51
